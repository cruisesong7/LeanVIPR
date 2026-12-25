import LeanVIPRTactic

/- Small development cases for the CAV study. Run with exact SCIP on PATH:
   lake env lean benchmarks/Smoke.lean
   Keep these cases out of the independent holdout. -/

namespace LeanVIPRSmoke

-- Same rational control as comparison/lp/LpCompare.lean.
theorem shared (x₀ x₁ : ℚ) (_ : x₀ ≤ 4) (_ : 2*x₁ ≤ 12)
    (_ : 3*x₀ + 2*x₁ ≤ 18) (_ : 0 ≤ x₀) (_ : 0 ≤ x₁) :
    3*x₀ + 5*x₁ ≤ 36 := by
  mip_maximize 3*x₀ + 5*x₁
  exact hbound

-- Synthetic example from the translation plan.
theorem mixed (x : ℤ) (y : ℝ) (h : 2 * (x : ℝ) = 1 + 2*y)
    (lo : 0 ≤ y) (hi : y ≤ 1/4) : False := by
  mip

-- Same integer formulation as comparison/lp/LpIndicator.lean.
theorem integerBound (z x : ℤ) (_ : 0 ≤ z) (_ : z ≤ 1) (_ : 0 ≤ x) (_ : x ≤ 10)
    (_ : x ≤ 10 * z) (_ : x + 4 * z ≤ 12) : 3 * x - 5 * z ≤ 19 := by
  mip

-- Manual translation of SMT-LIB 2025 QF_LRA, meti-tarski/polypaver/bench-exp-3d,
-- polypaver-bench-exp-3d-chunk-0047.smt2. Keep all seven conjuncts.
theorem meti (x y z : ℝ) (row : z ≤ -14/9 + x*(-1) + y*(-1))
    (_ : z ≤ 1) (_ : y ≤ 1) (_ : x ≤ 1) (_ : 0 ≤ z) (_ : 0 ≤ y) (_ : 0 ≤ x) :
    False := by
  mip

theorem metiLinear (x y z : ℝ) (row : z ≤ -14/9 + x*(-1) + y*(-1))
    (_ : z ≤ 1) (_ : y ≤ 1) (_ : x ≤ 1) (_ : 0 ≤ z) (_ : 0 ≤ y) (_ : 0 ≤ x) :
    False := by
  linarith

-- Each pair must serve one unit between them. The two capacity constraints
-- and the upper bounds on the sites already imply each share is in [0,1].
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
  mip

-- Assisted control. Eliminating the rational shares yields one row per pair.
theorem projected (a b c d : Int)
    (_ : 0 ≤ a) (_ : a ≤ 1) (_ : 0 ≤ b) (_ : b ≤ 1)
    (_ : 0 ≤ c) (_ : c ≤ 1) (_ : 0 ≤ d) (_ : d ≤ 1)
    (_ : 1 ≤ a + b) (_ : 1 ≤ a + c) (_ : 1 ≤ a + d)
    (_ : 1 ≤ b + c) (_ : 1 ≤ b + d) (_ : 1 ≤ c + d) :
    3 ≤ a + b + c + d := by
  grind

#print axioms shared
#print axioms mixed
#print axioms integerBound
#print axioms meti
#print axioms metiLinear
#print axioms facility
#print axioms projected

end LeanVIPRSmoke
