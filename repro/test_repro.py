"""Local regression tests for the reproduction scripts. No Lean executable needed."""
import gzip
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from export import ALLOWED, NAMES, audit, sha, verify_targets
from paths import parse, walk
import replay
from tools import HERE


def published(name):
    return json.loads((HERE / "results" / (name + ".json")).read_text(encoding="utf8"))


class Checks(unittest.TestCase):
    def test_records(self):
        verify_targets()
        record = published("verification")
        self.assertEqual(record["proof_commit"], published("reachability")["commit"])
        rebuild = published("rebuild")
        self.assertEqual(rebuild["exports"], record["inputs"])
        self.assertEqual(rebuild["status"], record["status"])
        self.assertEqual(rebuild["data"]["targets"], NAMES)
        self.assertTrue(rebuild["data"]["reader_probe"]["same_error"])
        self.assertEqual(rebuild["matching_lean4lean"]["status"], "PASS")
        self.assertEqual(record["targets"], NAMES)
        self.assertEqual(record["permitted_axioms"], ALLOWED)
        self.assertEqual(audit("\n".join(record["axiom_report"]), NAMES), sorted(ALLOWED))
        for side, sizes in published("exports").items():
            for key in ("bytes", "sha256"):
                self.assertEqual(sizes[key], record["inputs"][side][key])
        for name in replay.CHECKERS:
            row = record["export_checks"][name]
            self.assertEqual((row["code"], row["status"]), (0, "PASS"))
            self.assertEqual(rebuild["data"]["checks"][name]["status"], "PASS")
            self.assertTrue(replay.passed(name, row["output"], NAMES), name)
        reader = record["export_checks"]["lean4lean"]
        self.assertEqual(reader["status"], "INCOMPATIBLE")
        for row in [reader, record["arithmetic_reader_probe"]]:
            self.assertEqual(row["binary"], reader["binary"])
            self.assertEqual((row["code"], row["output"]), (1, replay.PROBE_FAILURE))
        self.assertEqual(record["fresh_olean"]["status"], "PASS")

    def test_reject_missing_duplicate_or_unapproved(self):
        lines = published("verification")["axiom_report"]
        for rows in (lines[:-1], lines + [lines[0]], [x.replace("propext", "sorryAx") for x in lines]):
            with self.assertRaises(ValueError):
                audit("\n".join(rows), NAMES)

    def test_incomplete_output(self):
        self.assertFalse(replay.passed("compare", "MATCH 5", NAMES))
        self.assertFalse(replay.passed("nanoda", "Checked 0 declarations with no errors", NAMES))
        for name in ("con-ron", "con-leche"):
            text = published("verification")["export_checks"][name]["output"]
            self.assertFalse(replay.passed(name, text.replace(NAMES[-1], NAMES[0]), NAMES))
            self.assertFalse(replay.passed(name, text.replace("(--verified)", ""), NAMES))

    def test_hashes_before_and_after_unpack(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(replay, "HERE", Path(tmp)):
            d = Path(tmp)
            (d / "results").mkdir()
            src = d / "solution.ndjson.gz"
            src.write_bytes(gzip.compress(b"123"))
            meta = dict(gzip_bytes=src.stat().st_size, gzip_sha256=sha(src), bytes=3, sha256="incorrect")
            manifest = d / "results/exports.json"
            manifest.write_text(json.dumps(dict(solution=meta)), encoding="utf8")
            content = src.read_bytes()
            src.write_bytes(content[:-1] + bytes([content[-1] ^ 1]))
            with self.assertRaisesRegex(ValueError, "Wrong release file"):
                replay.unpack(d, d, ("solution",))
            self.assertFalse((d / "solution.ndjson").exists())
            src.write_bytes(content)
            with self.assertRaisesRegex(ValueError, "Wrong decompressed content"):
                replay.unpack(d, d, ("solution",))

    def test_reader_exception_is_narrow(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(replay, "toolchain"), \
                patch.object(replay, "run_engine") as run:
            d = Path(tmp)
            for side in ("solution", "challenge"):
                (d / (side + ".ndjson")).write_bytes(b"fixture")
            good = (dict(status="PASS", code=0), "")
            bad = (dict(status="FAILED", code=1, binary_sha256="a"), replay.PROBE_FAILURE)
            for other in [good, (bad[0], "different error"), (dict(bad[0], binary_sha256="b"), bad[1])]:
                run.side_effect = [good] * len(replay.CHECKERS) + [bad, other]
                with self.assertRaisesRegex(ValueError, "Unexpected Lean4Lean"):
                    replay.verify_data(d, with_probe=True)
            run.side_effect = [good] * (len(replay.CHECKERS) - 1) + [(dict(status="NO_VERDICT"), "")]
            with self.assertRaisesRegex(ValueError, "no verdict"):
                replay.verify_data(d)

    def test_shortest_dependency_path(self):
        _, edges = parse("OrderFour.A\ta\tb\tc\nOrderFour.B\tb\tc\nOrderFour.C\tc\ta")
        self.assertEqual(walk(edges, "a"), {"a": None, "b": "a", "c": "a"})
        with self.assertRaises(ValueError):
            parse("OrderFour.A\ta\tb")


if __name__ == "__main__":
    unittest.main()
