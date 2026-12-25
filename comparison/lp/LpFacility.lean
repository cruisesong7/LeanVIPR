import LPTactic
import LPVerify
import LPBackendSoplexJSON
open LP

-- Keep the statement identical to LeanVIPRSmoke.facility in benchmarks/Smoke.lean.
-- Setting all sites and shares to 1/2 satisfies the relaxation at cost 2.
-- This guard records the pinned tactic's diagnostic on the mixed goal.
/-- error: lp: goal not entailed; residual -3 not ≥ 0 -/
#guard_msgs in
theorem facility (a b c d : Int) (ab ac ad bc bd cd : Rat)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (h1 : ab ≤ a) (h2 : 1 - ab ≤ b)
    (h3 : ac ≤ a) (h4 : 1 - ac ≤ c)
    (h5 : ad ≤ a) (h6 : 1 - ad ≤ d)
    (h7 : bc ≤ b) (h8 : 1 - bc ≤ c)
    (h9 : bd ≤ b) (h10 : 1 - bd ≤ d)
    (h11 : cd ≤ c) (h12 : 1 - cd ≤ d) :
    3 ≤ a + b + c + d := by
  lp
