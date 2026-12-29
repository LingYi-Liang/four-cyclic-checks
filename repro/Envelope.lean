import Four
set_option autoImplicit false
theorem AuditEnvelope.joint : Independent.FinitePaper ∧ Independent.CommonPaper ∧ Independent.RealisedPaper ∧ Independent.PeriodicPaper ∧ Independent.LineApplication :=
  And.intro CheckPaper.allConclusions (And.intro CheckPaper.shared (And.intro CheckPaper.attained (And.intro CheckPaper.periodic (CheckPaper.limitedLine))))
#print axioms AuditEnvelope.joint
