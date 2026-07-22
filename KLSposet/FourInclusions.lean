import KLSposet.Exponents
import KLSposet.SixCases

set_option autoImplicit false

namespace KLSposet

namespace Pinning

/-- The finite cyclic interval `T = {j+1, ..., j+length+1}` used in case
(P.a), represented by its linear enumeration. -/
def paCyclicInterval {f : Nat} (j : ZMod f) (length : Nat) :
    Finset (ZMod f) :=
  (Finset.range (length + 1)).image fun k ↦ j + (k + 1 : Nat)

/-- A string of unit carries ending in a zero cannot wrap around the cyclic
index set, so its interval length is strictly smaller than the period. -/
theorem paPositiveString_length_lt_period {f length : Nat} (hf : 2 ≤ f)
    (j : ZMod f) (x : ZMod f → Int)
    (hOne : ∀ k, k ≤ length → x (j + (k : ZMod f)) = 1)
    (hEnd : x (j + (length + 1 : Nat)) = 0) :
    length + 1 < f := by
  by_contra hLength
  have hfLe : f ≤ length + 1 := Nat.le_of_not_gt hLength
  let k := length + 1 - f
  have hk : k ≤ length := by
    dsimp only [k]
    omega
  have hSplit : length + 1 = k + f := by
    dsimp only [k]
    omega
  have hIndex : j + (k : ZMod f) = j + (length + 1 : Nat) := by
    conv_rhs => rw [hSplit]
    push_cast
    simp
  have hOneAt := hOne k hk
  rw [hIndex, hEnd] at hOneAt
  omega

/-- Under the no-wrap bound, the linear enumeration of the case-(P.a)
cyclic interval has no repeated indices. -/
theorem paCyclicInterval_index_injective {f length : Nat}
    (j : ZMod f) (hLength : length + 1 < f) :
    ∀ ⦃a⦄, a ∈ Finset.range (length + 1) →
      ∀ ⦃b⦄, b ∈ Finset.range (length + 1) →
        j + (a + 1 : Nat) = j + (b + 1 : Nat) → a = b := by
  intro a ha b hb hIndex
  have haLt : a + 1 < f := by
    have := Finset.mem_range.mp ha
    omega
  have hbLt : b + 1 < f := by
    have := Finset.mem_range.mp hb
    omega
  have hCast : ((a + 1 : Nat) : ZMod f) = (b + 1 : Nat) :=
    add_left_cancel hIndex
  have hVal := congrArg ZMod.val hCast
  simp only [ZMod.val_natCast_of_lt haLt, ZMod.val_natCast_of_lt hbLt] at hVal
  omega

/-- Periodically extending the reduction of a chosen doubled lift gives
exactly that lift together with its half-period translate. -/
theorem periodicIndexSet_paCyclicInterval {f length : Nat} (hf : 2 ≤ f)
    (a : ZMod (2 * f)) :
    periodicIndexSet hf
        (↑(paCyclicInterval (periodicIndex hf a) length) : Set (ZMod f)) =
      (↑(paCyclicInterval a length) : Set (ZMod (2 * f))) ∪
        (↑(paCyclicInterval (a + (f : ZMod (2 * f))) length) :
          Set (ZMod (2 * f))) := by
  letI : NeZero (2 * f) := ⟨by omega⟩
  have hPeriodicAdd (b : ZMod (2 * f)) (n : Nat) :
      periodicIndex hf (b + (n : ZMod (2 * f))) =
        periodicIndex hf b + (n : ZMod f) := by
    rw [periodicIndex_eq_castHom, periodicIndex_eq_castHom]
    simp
  ext i
  constructor
  · intro hi
    change periodicIndex hf i ∈
      (↑(paCyclicInterval (periodicIndex hf a) length) : Set (ZMod f)) at hi
    have hi' : periodicIndex hf i ∈
        paCyclicInterval (periodicIndex hf a) length := hi
    rcases Finset.mem_image.mp hi' with ⟨k, hk, hki⟩
    have hPeriodic : periodicIndex hf i =
        periodicIndex hf (a + (k + 1 : Nat)) := by
      rw [hPeriodicAdd]
      exact hki.symm
    rcases (periodicIndex_eq_iff_eq_or_eq_add_half hf i
      (a + (k + 1 : Nat))).mp hPeriodic with hEq | hEq
    · left
      exact Finset.mem_image.mpr ⟨k, hk, hEq.symm⟩
    · right
      refine Finset.mem_image.mpr ⟨k, hk, ?_⟩
      rw [hEq]
      ring
  · rintro (hi | hi)
    · change periodicIndex hf i ∈
        (↑(paCyclicInterval (periodicIndex hf a) length) : Set (ZMod f))
      have hi' : i ∈ paCyclicInterval a length := hi
      rcases Finset.mem_image.mp hi' with ⟨k, hk, hki⟩
      refine Finset.mem_image.mpr ⟨k, hk, ?_⟩
      rw [← hki, hPeriodicAdd]
    · change periodicIndex hf i ∈
        (↑(paCyclicInterval (periodicIndex hf a) length) : Set (ZMod f))
      have hi' : i ∈
          paCyclicInterval (a + (f : ZMod (2 * f))) length := hi
      rcases Finset.mem_image.mp hi' with ⟨k, hk, hki⟩
      refine Finset.mem_image.mpr ⟨k, hk, ?_⟩
      rw [← hki, hPeriodicAdd, periodicIndex_add_half]

/-- A case-(P.a) interval shorter than the half-period is disjoint from its
half-period translate in the doubled cycle. -/
theorem paCyclicInterval_disjoint_add_half {f length : Nat}
    (a : ZMod (2 * f)) (hLength : length + 1 < f) :
    Disjoint (↑(paCyclicInterval a length) : Set (ZMod (2 * f)))
      (↑(paCyclicInterval (a + (f : ZMod (2 * f))) length) :
        Set (ZMod (2 * f))) := by
  apply Set.disjoint_left.mpr
  intro i hi hiHalf
  have hi' : i ∈ paCyclicInterval a length := hi
  have hiHalf' : i ∈
      paCyclicInterval (a + (f : ZMod (2 * f))) length := hiHalf
  rcases Finset.mem_image.mp hi' with ⟨k, hk, hki⟩
  rcases Finset.mem_image.mp hiHalf' with ⟨l, hl, hli⟩
  have hkLt : k + 1 < f := by
    have := Finset.mem_range.mp hk
    omega
  have hlLt : l + 1 < f := by
    have := Finset.mem_range.mp hl
    omega
  have hEq : a + (k + 1 : Nat) = a + (f + (l + 1) : Nat) := by
    calc
      a + (k + 1 : Nat) = i := hki
      _ = a + f + (l + 1 : Nat) := hli.symm
      _ = a + (f + (l + 1) : Nat) := by push_cast; ring
  have hCast : ((k + 1 : Nat) : ZMod (2 * f)) =
      (f + (l + 1) : Nat) := add_left_cancel hEq
  have hVal := congrArg ZMod.val hCast
  simp only [ZMod.val_natCast_of_lt (by omega : k + 1 < 2 * f),
    ZMod.val_natCast_of_lt (by omega : f + (l + 1) < 2 * f)] at hVal
  omega

/-- Membership in the half-period translate is equivalent to membership of
the half-period shift in the original doubled interval. -/
theorem mem_paCyclicInterval_add_half_iff {f length : Nat}
    (a i : ZMod (2 * f)) :
    i ∈ (↑(paCyclicInterval (a + (f : ZMod (2 * f))) length) :
        Set (ZMod (2 * f))) ↔
      i + f ∈ (↑(paCyclicInterval a length) : Set (ZMod (2 * f))) := by
  constructor
  · intro hi
    have hi' : i ∈
        paCyclicInterval (a + (f : ZMod (2 * f))) length := hi
    rcases Finset.mem_image.mp hi' with ⟨k, hk, hki⟩
    refine Finset.mem_image.mpr ⟨k, hk, ?_⟩
    calc
      a + (k + 1 : Nat) = a + (k + 1 : Nat) + (2 * f : Nat) := by simp
      _ = (a + f + (k + 1 : Nat)) + f := by push_cast; ring
      _ = i + f := by rw [hki]
  · intro hi
    have hi' : i + f ∈ paCyclicInterval a length := hi
    rcases Finset.mem_image.mp hi' with ⟨k, hk, hki⟩
    refine Finset.mem_image.mpr ⟨k, hk, ?_⟩
    apply add_right_cancel (b := (f : ZMod (2 * f)))
    calc
      (a + f + (k + 1 : Nat)) + f =
          a + (k + 1 : Nat) + (2 * f : Nat) := by push_cast; ring
      _ = a + (k + 1 : Nat) := by simp
      _ = i + f := hki

/-- The niveau-one profile sum over the concrete cyclic interval is the sum
over its linear enumeration when the interval does not wrap. -/
theorem niveauOneProfileSum_paCyclicInterval {p f length : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (j : ZMod f) (hLength : length + 1 < f) :
    niveauOneProfileSum hf sigma
        (↑(paCyclicInterval j length) : Set (ZMod f)) =
      ∑ k ∈ Finset.range (length + 1),
        (sigma.u (j + (k + 1 : Nat)) : ZMod (p ^ f - 1)) *
          inversePower p f hf (j + (k + 1 : Nat)) := by
  classical
  letI : NeZero f := ⟨by omega⟩
  rw [niveauOneProfileSum]
  symm
  refine Finset.sum_bij (fun k _ ↦ j + (k + 1 : Nat)) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe]
    exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
  · intro a ha b hb hab
    exact paCyclicInterval_index_injective j hLength ha hb hab
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hi
    rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩
  · intro k hk
    rfl

/-- The arithmetic rigidity used while feeding the target coordinates back
into the case-(P.a) carry equation. -/
theorem paInteriorCarryStep {p : Nat} (hp3 : 3 ≤ p)
    {epsilon a b : Int} (hepsilon : epsilon = 1 ∨ epsilon = -1)
    (ha : |a| ≤ 2) (hb : |b| ≤ 2) (haOdd : Odd a) (hbOdd : Odd b)
    (hEquation : epsilon * ((p - 1 : Nat) : Int) = (p : Int) * a - b) :
    (a = 1 ∧ b = 1 ∧ epsilon = 1) ∨
      (a = -1 ∧ b = -1 ∧ epsilon = -1) := by
  rcases abs_le.mp ha with ⟨haLower, haUpper⟩
  rcases abs_le.mp hb with ⟨hbLower, hbUpper⟩
  rcases haOdd with ⟨ka, hka⟩
  rcases hbOdd with ⟨kb, hkb⟩
  have haCases : a = -1 ∨ a = 1 := by omega
  have hbCases : b = -1 ∨ b = 1 := by omega
  rcases hepsilon with hepsilon | hepsilon <;>
    rcases haCases with haValue | haValue <;>
    rcases hbCases with hbValue | hbValue
  all_goals simp [hepsilon, haValue, hbValue] at hEquation ⊢
  all_goals omega

/-- The analogous arithmetic rigidity at the zero-carry endpoint of the
case-(P.a) positive string. -/
theorem paEndpointCarryStep {p : Nat} (hp3 : 3 ≤ p)
    {epsilon a b : Int} (hepsilon : epsilon = 1 ∨ epsilon = -1)
    (ha : |a| ≤ 2) (hb : |b| ≤ 2) (haOdd : Odd a) (hbEven : Even b)
    (hEquation : epsilon * (p : Int) = (p : Int) * a - b) :
    (a = 1 ∧ b = 0 ∧ epsilon = 1) ∨
      (a = -1 ∧ b = 0 ∧ epsilon = -1) := by
  rcases abs_le.mp ha with ⟨haLower, haUpper⟩
  rcases abs_le.mp hb with ⟨hbLower, hbUpper⟩
  rcases haOdd with ⟨ka, hka⟩
  rcases hbEven with ⟨kb, hkb⟩
  have haCases : a = -1 ∨ a = 1 := by omega
  rcases hepsilon with hepsilon | hepsilon <;>
    rcases haCases with haValue | haValue
  all_goals simp [hepsilon, haValue] at hEquation ⊢
  all_goals omega

/-- Feeding the case-(P.a) target coordinates back through a finite carry
string gives exactly the two constant-sign branches in the manuscript. -/
theorem paPositiveStringDichotomy {p length : Nat} (hp3 : 3 ≤ p)
    (x epsilon : Nat → Int)
    (hepsilon : ∀ k, 1 ≤ k → k ≤ length + 1 →
      epsilon k = 1 ∨ epsilon k = -1)
    (hxBound : ∀ k, k ≤ length + 1 → |x k| ≤ 2)
    (hxOdd : ∀ k, k ≤ length → Odd (x k))
    (hxEndEven : Even (x (length + 1)))
    (hInterior : ∀ k, 1 ≤ k → k ≤ length →
      epsilon k * ((p - 1 : Nat) : Int) =
        (p : Int) * x (k - 1) - x k)
    (hEndpoint : epsilon (length + 1) * (p : Int) =
      (p : Int) * x length - x (length + 1)) :
    ((∀ k, k ≤ length → x k = 1) ∧
        (∀ k, 1 ≤ k → k ≤ length + 1 → epsilon k = 1) ∧
        x (length + 1) = 0) ∨
      ((∀ k, k ≤ length → x k = -1) ∧
        (∀ k, 1 ≤ k → k ≤ length + 1 → epsilon k = -1) ∧
        x (length + 1) = 0) := by
  have hEnd := paEndpointCarryStep hp3
    (hepsilon (length + 1) (by omega) (by omega))
    (hxBound length (by omega)) (hxBound (length + 1) (by omega))
    (hxOdd length (by omega)) hxEndEven hEndpoint
  rcases hEnd with hEndPositive | hEndNegative
  · left
    have hxPositive : ∀ k, k ≤ length → x k = 1 := by
      intro k hk
      exact Nat.decreasingInduction (n := length)
        (motive := fun k _hk ↦ x k = 1) (fun k hk ih ↦ by
          have hStep := paInteriorCarryStep hp3
            (hepsilon (k + 1) (by omega) (by omega))
            (hxBound k (by omega)) (hxBound (k + 1) (by omega))
            (hxOdd k (by omega)) (hxOdd (k + 1) (by omega))
            (hInterior (k + 1) (by omega) (by omega))
          rcases hStep with hStepPositive | hStepNegative
          · exact hStepPositive.1
          · omega)
        hEndPositive.1 hk
    refine ⟨hxPositive, ?_, hEndPositive.2.1⟩
    intro k hkPositive hkEnd
    by_cases hkEndpoint : k = length + 1
    · simpa only [hkEndpoint] using hEndPositive.2.2
    · have hkInterior : k ≤ length := by omega
      have hkPred : k - 1 ≤ length := by omega
      have hStep := paInteriorCarryStep hp3
        (hepsilon k hkPositive hkEnd)
        (hxBound (k - 1) (by omega)) (hxBound k (by omega))
        (hxOdd (k - 1) hkPred) (hxOdd k hkInterior)
        (hInterior k hkPositive hkInterior)
      rcases hStep with hStepPositive | hStepNegative
      · exact hStepPositive.2.2
      · have := hxPositive k hkInterior
        omega
  · right
    have hxNegative : ∀ k, k ≤ length → x k = -1 := by
      intro k hk
      exact Nat.decreasingInduction (n := length)
        (motive := fun k _hk ↦ x k = -1) (fun k hk ih ↦ by
          have hStep := paInteriorCarryStep hp3
            (hepsilon (k + 1) (by omega) (by omega))
            (hxBound k (by omega)) (hxBound (k + 1) (by omega))
            (hxOdd k (by omega)) (hxOdd (k + 1) (by omega))
            (hInterior (k + 1) (by omega) (by omega))
          rcases hStep with hStepPositive | hStepNegative
          · omega
          · exact hStepNegative.1)
        hEndNegative.1 hk
    refine ⟨hxNegative, ?_, hEndNegative.2.1⟩
    intro k hkPositive hkEnd
    by_cases hkEndpoint : k = length + 1
    · simpa only [hkEndpoint] using hEndNegative.2.2
    · have hkInterior : k ≤ length := by omega
      have hkPred : k - 1 ≤ length := by omega
      have hStep := paInteriorCarryStep hp3
        (hepsilon k hkPositive hkEnd)
        (hxBound (k - 1) (by omega)) (hxBound k (by omega))
        (hxOdd (k - 1) hkPred) (hxOdd k hkInterior)
        (hInterior k hkPositive hkInterior)
      rcases hStep with hStepPositive | hStepNegative
      · have := hxNegative k hkInterior
        omega
      · exact hStepNegative.2.2

/-- A finite string of carry differences telescopes against the inverse-power
weights. This is the arithmetic core of the signed interval sum in case
(P.b), before substituting its initial carry `1` and terminal carry `0`. -/
theorem pbCarryIntervalWeightedSum {p n length : Nat}
    (hp : 1 ≤ p) (hn : 2 ≤ n) (j : ZMod n) (x : Nat → Int) :
    (∑ k ∈ Finset.range (length + 1),
        (↑((p : Int) * x k - x (k + 1)) : ZMod (p ^ n - 1)) *
          inversePower p n hn (j + (k + 1 : Nat))) =
      (x 0 : ZMod (p ^ n - 1)) * inversePower p n hn j -
        (x (length + 1) : ZMod (p ^ n - 1)) *
          inversePower p n hn (j + (length + 1 : Nat)) := by
  induction length with
  | zero =>
      have hRecurrence := inversePower_succ p n hp hn j
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_one]
      rw [← hRecurrence]
      ring
  | succ length ih =>
      have hRecurrence := inversePower_succ p n hp hn
        (j + (length + 1 : Nat))
      have hIndex : j + (length + 1 : Nat) + 1 =
          j + (length + 2 : Nat) := by
        push_cast
        ring
      rw [hIndex] at hRecurrence
      rw [Finset.sum_range_succ, ih]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      rw [← hRecurrence]
      ring

/-- Restricting a translation exponent to a non-wrapping cyclic interval is
the weighted sum over its linear enumeration. -/
theorem translationExponent_paCyclicInterval {p n length : Nat}
    (hn : 2 ≤ n) (j : ZMod n) (hLength : length + 1 < n)
    (v : ZMod n → Int) :
    translationExponent p n hn (fun i ↦
        (↑(paCyclicInterval j length) : Set (ZMod n)).indicator
          (fun _ ↦ (1 : Int)) i * v i) =
      ∑ k ∈ Finset.range (length + 1),
        (v (j + (k + 1 : Nat)) : ZMod (p ^ n - 1)) *
          inversePower p n hn (j + (k + 1 : Nat)) := by
  classical
  letI : NeZero n := ⟨by omega⟩
  rw [translationExponent]
  simp only [Set.indicator, Int.cast_ite, Int.cast_zero, ite_mul, one_mul,
    zero_mul]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun k _ ↦ j + (k + 1 : Nat)) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe]
    exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
  · intro a ha b hb hab
    exact paCyclicInterval_index_injective j hLength ha hb hab
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_coe] at hi
    rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩
  · intro k hk
    rfl

/-- The `p - 1` interior coordinates followed by the terminal coordinate `p`
in case (P.a) telescope to the inverse power at the start of the interval. -/
theorem paPositiveIntervalWeightedSum {p n length : Nat}
    (hp : 1 ≤ p) (hn : 2 ≤ n) (j : ZMod n) :
    (∑ k ∈ Finset.range length,
        (((p - 1 : Nat) : ZMod (p ^ n - 1)) *
          inversePower p n hn (j + (k + 1 : Nat)))) +
        (p : ZMod (p ^ n - 1)) *
          inversePower p n hn (j + (length + 1 : Nat)) =
      inversePower p n hn j := by
  induction length with
  | zero =>
      simpa using inversePower_succ p n hp hn j
  | succ length ih =>
      have hpCast : ((p - 1 : Nat) : ZMod (p ^ n - 1)) = p - 1 :=
        calc
          ((p - 1 : Nat) : ZMod (p ^ n - 1)) =
              (p : ZMod (p ^ n - 1)) - (1 : Nat) := Nat.cast_sub hp
          _ = (p : ZMod (p ^ n - 1)) - 1 := by norm_num
      simp_rw [hpCast] at ih ⊢
      have hIndex : j + (length + 1 : Nat) + 1 =
          j + (length + 2 : Nat) := by
        push_cast
        ring
      have hRecurrence := inversePower_succ p n hp hn
        (j + (length + 1 : Nat))
      rw [hIndex] at hRecurrence
      rw [Finset.sum_range_succ, hRecurrence]
      rw [← ih]
      ring

/-- The target coordinates on a niveau-one case-(P.a) interval have total
weighted contribution equal to the inverse power at its initial index. -/
theorem niveauOne_paTargetIntervalWeightedSum {p f length : Nat}
    (hp : 1 ≤ p) (hf : 2 ≤ f) (sigma' : PhantomWeight p f) (j : ZMod f)
    (hInterior : ∀ k, k < length →
      sigma'.u (j + (k + 1 : Nat)) = p - 1)
    (hEndpoint : sigma'.u (j + (length + 1 : Nat)) = p) :
    (∑ k ∈ Finset.range length,
        (sigma'.u (j + (k + 1 : Nat)) : ZMod (p ^ f - 1)) *
          inversePower p f hf (j + (k + 1 : Nat))) +
        (sigma'.u (j + (length + 1 : Nat)) : ZMod (p ^ f - 1)) *
          inversePower p f hf (j + (length + 1 : Nat)) =
      inversePower p f hf j := by
  calc
    _ = (∑ k ∈ Finset.range length,
          (((p - 1 : Nat) : ZMod (p ^ f - 1)) *
            inversePower p f hf (j + (k + 1 : Nat)))) +
          (p : ZMod (p ^ f - 1)) *
            inversePower p f hf (j + (length + 1 : Nat)) := by
      congr 1
      · apply Finset.sum_congr rfl
        intro k hk
        rw [hInterior k (Finset.mem_range.mp hk)]
      · rw [hEndpoint]
    _ = inversePower p f hf j :=
      paPositiveIntervalWeightedSum hp hf j

/-- The concrete niveau-one case-(P.a) interval has weighted profile sum
equal to the inverse power at the start of the positive string. -/
theorem niveauOneProfileSum_paCyclicInterval_eq_inversePower
    {p f length : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    (sigma' : PhantomWeight p f) (j : ZMod f)
    (hLength : length + 1 < f)
    (hInterior : ∀ k, k < length →
      sigma'.u (j + (k + 1 : Nat)) = p - 1)
    (hEndpoint : sigma'.u (j + (length + 1 : Nat)) = p) :
    niveauOneProfileSum hf sigma'
        (↑(paCyclicInterval j length) : Set (ZMod f)) =
      inversePower p f hf j := by
  rw [niveauOneProfileSum_paCyclicInterval hf sigma' j hLength,
    Finset.sum_range_succ]
  exact niveauOne_paTargetIntervalWeightedSum hp hf sigma' j hInterior hEndpoint

/-- The same target-coordinate telescoping identity on a chosen lift of a
niveau-two case-(P.a) interval. -/
theorem niveauTwo_paTargetIntervalWeightedSum {p f length : Nat}
    (hp : 1 ≤ p) (hf : 2 ≤ f) (sigma' : PhantomWeight p f)
    (a : ZMod (2 * f))
    (hInterior : ∀ k, k < length →
      sigma'.periodicU hf (a + (k + 1 : Nat)) = p - 1)
    (hEndpoint : sigma'.periodicU hf (a + (length + 1 : Nat)) = p) :
    (∑ k ∈ Finset.range length,
        (sigma'.periodicU hf (a + (k + 1 : Nat)) :
            ZMod (p ^ (2 * f) - 1)) *
          niveauTwoFundamentalExponent p f hf (a + (k + 1 : Nat))) +
        (sigma'.periodicU hf (a + (length + 1 : Nat)) :
            ZMod (p ^ (2 * f) - 1)) *
          niveauTwoFundamentalExponent p f hf (a + (length + 1 : Nat)) =
      niveauTwoFundamentalExponent p f hf a := by
  calc
    _ = (∑ k ∈ Finset.range length,
          (((p - 1 : Nat) : ZMod (p ^ (2 * f) - 1)) *
            niveauTwoFundamentalExponent p f hf (a + (k + 1 : Nat)))) +
          (p : ZMod (p ^ (2 * f) - 1)) *
            niveauTwoFundamentalExponent p f hf
              (a + (length + 1 : Nat)) := by
      congr 1
      · apply Finset.sum_congr rfl
        intro k hk
        rw [hInterior k (Finset.mem_range.mp hk)]
      · rw [hEndpoint]
    _ = niveauTwoFundamentalExponent p f hf a := by
      simpa only [niveauTwoFundamentalExponent] using
        paPositiveIntervalWeightedSum hp (by omega : 2 ≤ 2 * f) a

/-- The niveau-two profile sum over one chosen lift of the case-(P.a)
interval is its linear weighted enumeration. -/
theorem niveauTwoProfileSum_paCyclicInterval {p f length : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (a : ZMod (2 * f))
    (hLength : length + 1 < f) :
    niveauTwoProfileSum hf sigma
        (↑(paCyclicInterval a length) : Set (ZMod (2 * f))) =
      ∑ k ∈ Finset.range (length + 1),
        (sigma.periodicU hf (a + (k + 1 : Nat)) :
            ZMod (p ^ (2 * f) - 1)) *
          niveauTwoFundamentalExponent p f hf (a + (k + 1 : Nat)) := by
  classical
  letI : NeZero (2 * f) := ⟨by omega⟩
  rw [niveauTwoProfileSum]
  symm
  refine Finset.sum_bij (fun k _ ↦ a + (k + 1 : Nat)) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe]
    exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
  · intro k hk l hl hkl
    exact paCyclicInterval_index_injective a (by omega) hk hl hkl
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hi
    rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩
  · intro k hk
    rfl

/-- On one chosen lift, the concrete niveau-two case-(P.a) interval has
weighted profile sum equal to the fundamental exponent at its start. -/
theorem niveauTwoProfileSum_paCyclicInterval_eq_fundamentalExponent
    {p f length : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    (sigma' : PhantomWeight p f) (a : ZMod (2 * f))
    (hLength : length + 1 < f)
    (hInterior : ∀ k, k < length →
      sigma'.periodicU hf (a + (k + 1 : Nat)) = p - 1)
    (hEndpoint : sigma'.periodicU hf (a + (length + 1 : Nat)) = p) :
    niveauTwoProfileSum hf sigma'
        (↑(paCyclicInterval a length) : Set (ZMod (2 * f))) =
      niveauTwoFundamentalExponent p f hf a := by
  rw [niveauTwoProfileSum_paCyclicInterval hf sigma' a hLength,
    Finset.sum_range_succ]
  exact niveauTwo_paTargetIntervalWeightedSum hp hf sigma' a hInterior hEndpoint

/-- Toggling a contained subset out of a niveau-one target carrier subtracts
exactly that subset's weighted profile contribution. -/
theorem niveauOneProfileSum_symmDiff_of_subset {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (K T : Set (ZMod f)) (hTK : T ⊆ K) :
    niveauOneProfileSum hf sigma (symmDiff K T) =
      niveauOneProfileSum hf sigma K - niveauOneProfileSum hf sigma T := by
  rw [← translationExponent_niveauOne_indicator,
    ← translationExponent_niveauOne_indicator,
    ← translationExponent_niveauOne_indicator, ← translationExponent_sub]
  apply congrArg (translationExponent p f hf)
  funext i
  by_cases hiT : i ∈ T
  · have hiK : i ∈ K := hTK hiT
    simp [Profile.indicator, Profile.Contains, Profile.set,
      Set.mem_symmDiff, hiT, hiK]
  · by_cases hiK : i ∈ K <;>
      simp [Profile.indicator, Profile.Contains, Profile.set,
        Set.mem_symmDiff, hiT, hiK]

/-- Toggling a disjoint subset into a niveau-one target carrier adds exactly
that subset's weighted profile contribution. -/
theorem niveauOneProfileSum_symmDiff_of_disjoint {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (K T : Set (ZMod f))
    (hDisjoint : Disjoint K T) :
    niveauOneProfileSum hf sigma (symmDiff K T) =
      niveauOneProfileSum hf sigma K + niveauOneProfileSum hf sigma T := by
  rw [← translationExponent_niveauOne_indicator,
    ← translationExponent_niveauOne_indicator,
    ← translationExponent_niveauOne_indicator, ← translationExponent_add]
  apply congrArg (translationExponent p f hf)
  funext i
  by_cases hiT : i ∈ T
  · have hiK : i ∉ K := fun h ↦ Set.disjoint_left.mp hDisjoint h hiT
    simp [Profile.indicator, Profile.Contains, Profile.set,
      Set.mem_symmDiff, hiT, hiK]
  · by_cases hiK : i ∈ K <;>
      simp [Profile.indicator, Profile.Contains, Profile.set,
        Set.mem_symmDiff, hiT, hiK]

/-- Toggling an arbitrary niveau-one subset changes the profile sum by its
signed target-coordinate contribution: selected coordinates are removed and
unselected coordinates are inserted. This is the common identity behind both
the interval and singleton branches of case (P.b). -/
theorem niveauOneProfileSum_symmDiff_eq_add_signed {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (K T : Set (ZMod f)) :
    niveauOneProfileSum hf sigma (symmDiff K T) =
      niveauOneProfileSum hf sigma K +
        translationExponent p f hf (fun i ↦
          ((Profile.niveauOne T).indicator i : Int) *
            (Profile.niveauOne K).sign i * (sigma.u i : Int)) := by
  rw [← translationExponent_niveauOne_indicator,
    ← translationExponent_niveauOne_indicator, ← translationExponent_add]
  apply congrArg (translationExponent p f hf)
  funext i
  by_cases hiT : i ∈ T <;> by_cases hiK : i ∈ K <;>
    simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set,
      Set.mem_symmDiff, hiT, hiK]

/-- In the negative-start branch of case (P.b), the target carrier omits the
initial index and the target coordinate there is one, so toggling that
singleton adds exactly the initial inverse power. -/
theorem niveauOne_pbSingletonToggle {p f : Nat} (hf : 2 ≤ f)
    (sigma' : PhantomWeight p f) (K : Set (ZMod f)) (j : ZMod f)
    (hj : j ∉ K) (hu : sigma'.u j = 1) :
    niveauOneProfileSum hf sigma' (symmDiff K {j}) =
      niveauOneProfileSum hf sigma' K + inversePower p f hf j := by
  rw [niveauOneProfileSum_symmDiff_eq_add_signed]
  have hfun :
      (fun i : ZMod f ↦
        ((Profile.niveauOne ({j} : Set (ZMod f))).indicator i : Int) *
          (Profile.niveauOne K).sign i * (sigma'.u i : Int)) =
        (fun i : ZMod f ↦ if i = j then 1 else 0) := by
    funext i
    by_cases hij : i = j
    · subst i
      simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set,
        hj, hu]
    · simp [Profile.indicator, Profile.Contains, Profile.set, hij]
  rw [hfun, PhantomWeight.translationExponent_single]
  norm_num

/-- Toggling a contained subset out of a niveau-two carrier subtracts its
weighted contribution. This sum identity does not require either set itself
to satisfy the complementary-profile condition. -/
theorem niveauTwoProfileSum_symmDiff_of_subset {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (K T : Set (ZMod (2 * f))) (hTK : T ⊆ K) :
    niveauTwoProfileSum hf sigma (symmDiff K T) =
      niveauTwoProfileSum hf sigma K - niveauTwoProfileSum hf sigma T := by
  classical
  letI : NeZero (2 * f) := ⟨by omega⟩
  rw [niveauTwoProfileSum, niveauTwoProfileSum, niveauTwoProfileSum]
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases hiT : i ∈ T
  · have hiK : i ∈ K := hTK hiT
    simp [Set.mem_symmDiff, hiT, hiK]
  · by_cases hiK : i ∈ K <;>
      simp [Set.mem_symmDiff, hiT, hiK]

/-- Toggling a disjoint subset into a niveau-two carrier adds its weighted
contribution. -/
theorem niveauTwoProfileSum_symmDiff_of_disjoint {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (K T : Set (ZMod (2 * f)))
    (hDisjoint : Disjoint K T) :
    niveauTwoProfileSum hf sigma (symmDiff K T) =
      niveauTwoProfileSum hf sigma K + niveauTwoProfileSum hf sigma T := by
  classical
  letI : NeZero (2 * f) := ⟨by omega⟩
  rw [niveauTwoProfileSum, niveauTwoProfileSum, niveauTwoProfileSum]
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases hiT : i ∈ T
  · have hiK : i ∉ K := fun h ↦ Set.disjoint_left.mp hDisjoint h hiT
    simp [Set.mem_symmDiff, hiT, hiK]
  · by_cases hiK : i ∈ K <;>
      simp [Set.mem_symmDiff, hiT, hiK]

/-- Toggling an arbitrary subset of a niveau-two target carrier changes the
profile sum by the signed contribution of the toggled coordinates. The
carrier is complementary because its sign is a niveau-two profile; the
toggled set itself need not satisfy a profile condition. -/
theorem niveauTwoProfileSum_symmDiff_eq_add_signed {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (K T : Set (ZMod (2 * f)))
    (hK : ∀ i, i ∈ K ↔ i + f ∉ K) :
    niveauTwoProfileSum hf sigma (symmDiff K T) =
      niveauTwoProfileSum hf sigma K +
        translationExponent p (2 * f) (by omega) (fun i ↦
          T.indicator (fun _ ↦ (1 : Int)) i *
            (Profile.niveauTwo K hK).sign i *
              (sigma.periodicU hf i : Int)) := by
  classical
  letI : NeZero (2 * f) := ⟨by omega⟩
  rw [niveauTwoProfileSum, niveauTwoProfileSum, translationExponent]
  simp only [niveauTwoFundamentalExponent, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _hi
  by_cases hiT : i ∈ T <;> by_cases hiK : i ∈ K <;>
    simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set,
      Set.mem_symmDiff, hiT, hiK]

/-- If one chosen lift of the case-(P.a) interval lies in a complementary
niveau-two carrier, the manuscript's periodic toggle removes that lift and
inserts its half-period translate. Its net contribution is the factor
`1 - p^f` multiplying the starting fundamental exponent. -/
theorem niveauTwoProfileSum_periodicSymmDiff_paCyclicInterval_of_subset
    {p f length : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    (sigma' : PhantomWeight p f) (a : ZMod (2 * f))
    (K : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ K ↔ i + f ∉ K)
    (hLength : length + 1 < f)
    (hInterior : ∀ k, k < length →
      sigma'.periodicU hf (a + (k + 1 : Nat)) = p - 1)
    (hEndpoint : sigma'.periodicU hf (a + (length + 1 : Nat)) = p)
    (hSubset : (↑(paCyclicInterval a length) : Set (ZMod (2 * f))) ⊆ K) :
    niveauTwoProfileSum hf sigma'
        (symmDiff K (periodicIndexSet hf
          (↑(paCyclicInterval (periodicIndex hf a) length) : Set (ZMod f)))) =
      niveauTwoProfileSum hf sigma' K -
        (1 - (p : ZMod (p ^ (2 * f) - 1)) ^ f) *
          niveauTwoFundamentalExponent p f hf a := by
  let T : Set (ZMod (2 * f)) := ↑(paCyclicInterval a length)
  let Tf : Set (ZMod (2 * f)) :=
    ↑(paCyclicInterval (a + (f : ZMod (2 * f))) length)
  change T ⊆ K at hSubset
  have hPeriodic : periodicIndexSet hf
        (↑(paCyclicInterval (periodicIndex hf a) length) : Set (ZMod f)) =
      T ∪ Tf := by
    simpa only [T, Tf] using periodicIndexSet_paCyclicInterval hf a
  rw [hPeriodic]
  have hTTf : Disjoint T Tf := by
    simpa only [T, Tf] using paCyclicInterval_disjoint_add_half a hLength
  have hShift : ∀ i, i ∈ Tf ↔ i + f ∈ T := by
    intro i
    simpa only [T, Tf] using mem_paCyclicInterval_add_half_iff a i
  have hKDisjointTf : Disjoint K Tf := by
    apply Set.disjoint_left.mpr
    intro i hiK hiTf
    have hiKHalf : i + f ∈ K := hSubset ((hShift i).mp hiTf)
    exact (hComplementary i).mp hiK hiKHalf
  have hAfterDisjointTf : Disjoint (symmDiff K T) Tf := by
    apply Set.disjoint_left.mpr
    intro i hiSymm hiTf
    have hiNotK : i ∉ K := fun hiK ↦
      Set.disjoint_left.mp hKDisjointTf hiK hiTf
    have hiNotT : i ∉ T := fun hiT ↦
      Set.disjoint_left.mp hTTf hiT hiTf
    simp [Set.mem_symmDiff, hiNotK, hiNotT] at hiSymm
  have hSymm : symmDiff K (T ∪ Tf) = symmDiff (symmDiff K T) Tf := by
    ext i
    by_cases hiT : i ∈ T
    · have hiTf : i ∉ Tf := fun h ↦ Set.disjoint_left.mp hTTf hiT h
      simp [Set.mem_symmDiff, hiT, hiTf]
    · by_cases hiTf : i ∈ Tf <;>
        simp [Set.mem_symmDiff, hiT, hiTf]
  rw [hSymm,
    niveauTwoProfileSum_symmDiff_of_disjoint hf sigma' (symmDiff K T) Tf
      hAfterDisjointTf,
    niveauTwoProfileSum_symmDiff_of_subset hf sigma' K T hSubset]
  have hHalfPeriodicU (i : ZMod (2 * f)) :
      sigma'.periodicU hf (i + f) = sigma'.periodicU hf i := by
    simp only [PhantomWeight.periodicU]
    rw [periodicIndex_add_half]
  have hInteriorHalf : ∀ k, k < length →
      sigma'.periodicU hf
          (a + (f : ZMod (2 * f)) + (k + 1 : Nat)) = p - 1 := by
    intro k hk
    have hIndex : a + (f : ZMod (2 * f)) + (k + 1 : Nat) =
        a + (k + 1 : Nat) + f := by
      push_cast
      ring
    calc
      sigma'.periodicU hf (a + (f : ZMod (2 * f)) + (k + 1 : Nat)) =
          sigma'.periodicU hf (a + (k + 1 : Nat) + f) := by rw [hIndex]
      _ = sigma'.periodicU hf (a + (k + 1 : Nat)) :=
        hHalfPeriodicU (a + (k + 1 : Nat))
      _ = p - 1 := hInterior k hk
  have hEndpointHalf : sigma'.periodicU hf
      (a + (f : ZMod (2 * f)) + (length + 1 : Nat)) = p := by
    have hIndex : a + (f : ZMod (2 * f)) + (length + 1 : Nat) =
        a + (length + 1 : Nat) + f := by
      push_cast
      ring
    calc
      sigma'.periodicU hf
          (a + (f : ZMod (2 * f)) + (length + 1 : Nat)) =
          sigma'.periodicU hf (a + (length + 1 : Nat) + f) := by
            rw [hIndex]
      _ = sigma'.periodicU hf (a + (length + 1 : Nat)) :=
        hHalfPeriodicU (a + (length + 1 : Nat))
      _ = p := hEndpoint
  have hSumT : niveauTwoProfileSum hf sigma' T =
      niveauTwoFundamentalExponent p f hf a := by
    simpa only [T] using
      niveauTwoProfileSum_paCyclicInterval_eq_fundamentalExponent
        hp hf sigma' a hLength hInterior hEndpoint
  have hSumTf : niveauTwoProfileSum hf sigma' Tf =
      niveauTwoFundamentalExponent p f hf
        (a + (f : ZMod (2 * f))) := by
    simpa only [Tf] using
      niveauTwoProfileSum_paCyclicInterval_eq_fundamentalExponent hp hf sigma'
        (a + (f : ZMod (2 * f))) hLength hInteriorHalf hEndpointHalf
  have hTwiceHalf : a + (f : ZMod (2 * f)) + (f : Nat) = a := by
    calc
      a + (f : ZMod (2 * f)) + (f : Nat) = a + (2 * f : Nat) := by
        push_cast
        ring
      _ = a := by simp
  have hHalfExponent :
      niveauTwoFundamentalExponent p f hf (a + (f : ZMod (2 * f))) =
        (p : ZMod (p ^ (2 * f) - 1)) ^ f *
          niveauTwoFundamentalExponent p f hf a := by
    have hRecurrence := niveauTwoFundamentalExponent_add_nat p f hp hf
      (a + (f : ZMod (2 * f))) f
    rw [hTwiceHalf] at hRecurrence
    exact hRecurrence.symm
  rw [hSumT, hSumTf, hHalfExponent]
  ring

/-- If one chosen lift of the case-(P.a) interval is disjoint from a
complementary niveau-two carrier, the periodic toggle inserts that lift and
removes its half-period translate. -/
theorem niveauTwoProfileSum_periodicSymmDiff_paCyclicInterval_of_disjoint
    {p f length : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    (sigma' : PhantomWeight p f) (a : ZMod (2 * f))
    (K : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ K ↔ i + f ∉ K)
    (hLength : length + 1 < f)
    (hInterior : ∀ k, k < length →
      sigma'.periodicU hf (a + (k + 1 : Nat)) = p - 1)
    (hEndpoint : sigma'.periodicU hf (a + (length + 1 : Nat)) = p)
    (hDisjoint : Disjoint K
      (↑(paCyclicInterval a length) : Set (ZMod (2 * f)))) :
    niveauTwoProfileSum hf sigma'
        (symmDiff K (periodicIndexSet hf
          (↑(paCyclicInterval (periodicIndex hf a) length) : Set (ZMod f)))) =
      niveauTwoProfileSum hf sigma' K +
        (1 - (p : ZMod (p ^ (2 * f) - 1)) ^ f) *
          niveauTwoFundamentalExponent p f hf a := by
  let T : Set (ZMod (2 * f)) := ↑(paCyclicInterval a length)
  let Tf : Set (ZMod (2 * f)) :=
    ↑(paCyclicInterval (a + (f : ZMod (2 * f))) length)
  change Disjoint K T at hDisjoint
  have hPeriodic : periodicIndexSet hf
        (↑(paCyclicInterval (periodicIndex hf a) length) : Set (ZMod f)) =
      T ∪ Tf := by
    simpa only [T, Tf] using periodicIndexSet_paCyclicInterval hf a
  rw [hPeriodic]
  have hTTf : Disjoint T Tf := by
    simpa only [T, Tf] using paCyclicInterval_disjoint_add_half a hLength
  have hShift : ∀ i, i ∈ Tf ↔ i + f ∈ T := by
    intro i
    simpa only [T, Tf] using mem_paCyclicInterval_add_half_iff a i
  have hTfSubsetK : Tf ⊆ K := by
    intro i hiTf
    have hiTHalf : i + f ∈ T := (hShift i).mp hiTf
    have hiNotKHalf : i + f ∉ K := fun hiKHalf ↦
      Set.disjoint_left.mp hDisjoint hiKHalf hiTHalf
    exact (hComplementary i).mpr hiNotKHalf
  have hTfSubsetAfter : Tf ⊆ symmDiff K T := by
    intro i hiTf
    have hiK : i ∈ K := hTfSubsetK hiTf
    have hiNotT : i ∉ T := fun hiT ↦ Set.disjoint_left.mp hTTf hiT hiTf
    simp [Set.mem_symmDiff, hiK, hiNotT]
  have hSymm : symmDiff K (T ∪ Tf) = symmDiff (symmDiff K T) Tf := by
    ext i
    by_cases hiT : i ∈ T
    · have hiTf : i ∉ Tf := fun h ↦ Set.disjoint_left.mp hTTf hiT h
      simp [Set.mem_symmDiff, hiT, hiTf]
    · by_cases hiTf : i ∈ Tf <;>
        simp [Set.mem_symmDiff, hiT, hiTf]
  rw [hSymm,
    niveauTwoProfileSum_symmDiff_of_subset hf sigma' (symmDiff K T) Tf
      hTfSubsetAfter,
    niveauTwoProfileSum_symmDiff_of_disjoint hf sigma' K T hDisjoint]
  have hHalfPeriodicU (i : ZMod (2 * f)) :
      sigma'.periodicU hf (i + f) = sigma'.periodicU hf i := by
    simp only [PhantomWeight.periodicU]
    rw [periodicIndex_add_half]
  have hInteriorHalf : ∀ k, k < length →
      sigma'.periodicU hf
          (a + (f : ZMod (2 * f)) + (k + 1 : Nat)) = p - 1 := by
    intro k hk
    have hIndex : a + (f : ZMod (2 * f)) + (k + 1 : Nat) =
        a + (k + 1 : Nat) + f := by
      push_cast
      ring
    calc
      sigma'.periodicU hf (a + (f : ZMod (2 * f)) + (k + 1 : Nat)) =
          sigma'.periodicU hf (a + (k + 1 : Nat) + f) := by rw [hIndex]
      _ = sigma'.periodicU hf (a + (k + 1 : Nat)) :=
        hHalfPeriodicU (a + (k + 1 : Nat))
      _ = p - 1 := hInterior k hk
  have hEndpointHalf : sigma'.periodicU hf
      (a + (f : ZMod (2 * f)) + (length + 1 : Nat)) = p := by
    have hIndex : a + (f : ZMod (2 * f)) + (length + 1 : Nat) =
        a + (length + 1 : Nat) + f := by
      push_cast
      ring
    calc
      sigma'.periodicU hf
          (a + (f : ZMod (2 * f)) + (length + 1 : Nat)) =
          sigma'.periodicU hf (a + (length + 1 : Nat) + f) := by rw [hIndex]
      _ = sigma'.periodicU hf (a + (length + 1 : Nat)) :=
        hHalfPeriodicU (a + (length + 1 : Nat))
      _ = p := hEndpoint
  have hSumT : niveauTwoProfileSum hf sigma' T =
      niveauTwoFundamentalExponent p f hf a := by
    simpa only [T] using
      niveauTwoProfileSum_paCyclicInterval_eq_fundamentalExponent
        hp hf sigma' a hLength hInterior hEndpoint
  have hSumTf : niveauTwoProfileSum hf sigma' Tf =
      niveauTwoFundamentalExponent p f hf
        (a + (f : ZMod (2 * f))) := by
    simpa only [Tf] using
      niveauTwoProfileSum_paCyclicInterval_eq_fundamentalExponent hp hf sigma'
        (a + (f : ZMod (2 * f))) hLength hInteriorHalf hEndpointHalf
  have hTwiceHalf : a + (f : ZMod (2 * f)) + (f : Nat) = a := by
    calc
      a + (f : ZMod (2 * f)) + (f : Nat) = a + (2 * f : Nat) := by
        push_cast
        ring
      _ = a := by simp
  have hHalfExponent :
      niveauTwoFundamentalExponent p f hf (a + (f : ZMod (2 * f))) =
        (p : ZMod (p ^ (2 * f) - 1)) ^ f *
          niveauTwoFundamentalExponent p f hf a := by
    have hRecurrence := niveauTwoFundamentalExponent_add_nat p f hp hf
      (a + (f : ZMod (2 * f))) f
    rw [hTwiceHalf] at hRecurrence
    exact hRecurrence.symm
  rw [hSumT, hSumTf, hHalfExponent]
  ring

/-- Removing the concrete case-(P.a) interval from a containing niveau-one
carrier subtracts the inverse power at the start of the positive string. -/
theorem niveauOneProfileSum_symmDiff_paCyclicInterval_of_subset
    {p f length : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    (sigma' : PhantomWeight p f) (j : ZMod f) (K : Set (ZMod f))
    (hLength : length + 1 < f)
    (hInterior : ∀ k, k < length →
      sigma'.u (j + (k + 1 : Nat)) = p - 1)
    (hEndpoint : sigma'.u (j + (length + 1 : Nat)) = p)
    (hSubset : (↑(paCyclicInterval j length) : Set (ZMod f)) ⊆ K) :
    niveauOneProfileSum hf sigma'
        (symmDiff K (↑(paCyclicInterval j length) : Set (ZMod f))) =
      niveauOneProfileSum hf sigma' K - inversePower p f hf j := by
  rw [niveauOneProfileSum_symmDiff_of_subset hf sigma' K _ hSubset,
    niveauOneProfileSum_paCyclicInterval_eq_inversePower
      hp hf sigma' j hLength hInterior hEndpoint]

/-- Inserting the concrete case-(P.a) interval into a disjoint niveau-one
carrier adds the inverse power at the start of the positive string. -/
theorem niveauOneProfileSum_symmDiff_paCyclicInterval_of_disjoint
    {p f length : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    (sigma' : PhantomWeight p f) (j : ZMod f) (K : Set (ZMod f))
    (hLength : length + 1 < f)
    (hInterior : ∀ k, k < length →
      sigma'.u (j + (k + 1 : Nat)) = p - 1)
    (hEndpoint : sigma'.u (j + (length + 1 : Nat)) = p)
    (hDisjoint : Disjoint K (↑(paCyclicInterval j length) : Set (ZMod f))) :
    niveauOneProfileSum hf sigma'
        (symmDiff K (↑(paCyclicInterval j length) : Set (ZMod f))) =
      niveauOneProfileSum hf sigma' K + inversePower p f hf j := by
  rw [niveauOneProfileSum_symmDiff_of_disjoint hf sigma' K _ hDisjoint,
    niveauOneProfileSum_paCyclicInterval_eq_inversePower
      hp hf sigma' j hLength hInterior hEndpoint]

/-- The case-(P.a) local alternative at a selected niveau-one coordinate. -/
-- KLSposet.Pinning.niveauOne_paAlternative formalizes \label{eq:Pa-alt} in poset.tex.
theorem niveauOne_paAlternative
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈ compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod f) (hi : i ∈ J) :
    (pin.pairedCarrySum hEmpty (.niveauOne J) hJ (i - 1) = 0 ∧
        pin.pairedCarrySum hEmpty (.niveauOne J) hJ i = 0) ∨
      (sigma.u i : Int) =
        (p : Int) * pin.pairedCarryDifference hEmpty (.niveauOne J) hJ (i - 1) -
          pin.pairedCarryDifference hEmpty (.niveauOne J) hJ i := by
  have hAlternative :=
    (pin.niveauOnePairedCarryAlternative_normalized hEmpty J hJ i).1 hi
  rcases pin.pairedCarry_bounds_or_exception hp3 hEmpty (.niveauOne J) hJ with
    hBounds | hExceptional
  · rcases hAlternative with hHomogeneous | hDifference
    · left
      exact boundedHomogeneousPair_eq_zero hp3
        (hBounds.1 (i - 1)) (hBounds.1 i) hHomogeneous
    · exact Or.inr hDifference
  · exact False.elim (hNotExceptional hExceptional)

/-- The case-(P.a) local alternative at a selected niveau-two coordinate. -/
-- KLSposet.Pinning.niveauTwo_paAlternative formalizes \label{eq:Pa-alt} in poset.tex.
theorem niveauTwo_paAlternative
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod (2 * f)) (hi : i ∈ J) :
    (pin.pairedCarrySum hEmpty (.niveauTwo J hComplementary) hJ (i - 1) = 0 ∧
        pin.pairedCarrySum hEmpty (.niveauTwo J hComplementary) hJ i = 0) ∨
      (sigma.periodicU hf i : Int) =
        (p : Int) * pin.pairedCarryDifference hEmpty
            (.niveauTwo J hComplementary) hJ (i - 1) -
          pin.pairedCarryDifference hEmpty (.niveauTwo J hComplementary) hJ i := by
  have hAlternative :=
    (pin.niveauTwoPairedCarryAlternative_normalized
      hEmpty J hComplementary hJ i).1 hi
  rcases pin.pairedCarry_bounds_or_exception hp3 hEmpty
      (.niveauTwo J hComplementary) hJ with hBounds | hExceptional
  · rcases hAlternative with hHomogeneous | hDifference
    · left
      exact boundedHomogeneousPair_eq_zero hp3
        (hBounds.1 (i - 1)) (hBounds.1 i) hHomogeneous
    · exact Or.inr hDifference
  · exact False.elim (hNotExceptional hExceptional)

/-- At the start of a niveau-one positive string, the nonhomogeneous
case-(P.a) alternative forces the source coordinate to equal `p` and the
preceding paired half-difference to equal one. -/
theorem niveauOne_paStartDifference
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈ compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod f) (hi : i ∈ J)
    (hBaseAt : pin.pinnedNiveauOneCarry ∅ hEmpty i = 1)
    (hCarryAt : pin.pinnedNiveauOneCarry J hJ i = 1)
    (hu : 1 < sigma.u i) :
    sigma.u i = p ∧
      pin.pairedCarryDifference hEmpty (.niveauOne J) hJ (i - 1) = 1 := by
  have hSumAt : pin.pairedCarrySum hEmpty (.niveauOne J) hJ i = 1 := by
    simp [pairedCarrySum, sameNiveauCarry, baseCarryAt, hBaseAt, hCarryAt]
  have hDifferenceAt :
      pin.pairedCarryDifference hEmpty (.niveauOne J) hJ i = 0 := by
    simp [pairedCarryDifference, sameNiveauCarry, baseCarryAt, hBaseAt, hCarryAt]
  rcases pin.niveauOne_paAlternative hp3 hNotExceptional hEmpty J hJ i hi with
    hHomogeneous | hDifference
  · rw [hSumAt] at hHomogeneous
    omega
  · rw [hDifferenceAt, sub_zero] at hDifference
    let d := pin.pairedCarryDifference hEmpty (.niveauOne J) hJ (i - 1)
    have hpNonnegative : (0 : Int) ≤ p := by omega
    have huPositive : (0 : Int) < sigma.u i := by omega
    have huUpper : (sigma.u i : Int) ≤ p := by
      exact_mod_cast sigma.u_le i
    have hdPositive : (0 : Int) < d := by
      dsimp only [d]
      nlinarith
    have hdOne : d = 1 := by
      have hdAtLeast : (1 : Int) ≤ d := by omega
      have hdAtMost : d ≤ 1 := by
        by_contra hd
        have hdTwo : (2 : Int) ≤ d := by omega
        have hMul := mul_le_mul_of_nonneg_left hdTwo hpNonnegative
        dsimp only [d] at hMul
        nlinarith
      omega
    have huEq : (sigma.u i : Int) = p := by
      simpa only [d, hdOne, mul_one] using hDifference
    exact ⟨by exact_mod_cast huEq, hdOne⟩

/-- The doubled-index version of `niveauOne_paStartDifference`. -/
theorem niveauTwo_paStartDifference
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod (2 * f)) (hi : i ∈ J)
    (hBaseAt : pin.pinnedNiveauOneCarry ∅ hEmpty (periodicIndex hf i) = 1)
    (hCarryAt : pin.pinnedNiveauTwoCarry J hComplementary hJ i = 1)
    (hu : 1 < sigma.periodicU hf i) :
    sigma.periodicU hf i = p ∧
      pin.pairedCarryDifference hEmpty (.niveauTwo J hComplementary) hJ
        (i - 1) = 1 := by
  have hSumAt :
      pin.pairedCarrySum hEmpty (.niveauTwo J hComplementary) hJ i = 1 := by
    simp [pairedCarrySum, sameNiveauCarry, baseCarryAt, hBaseAt, hCarryAt]
  have hDifferenceAt :
      pin.pairedCarryDifference hEmpty (.niveauTwo J hComplementary) hJ i = 0 := by
    simp [pairedCarryDifference, sameNiveauCarry, baseCarryAt, hBaseAt, hCarryAt]
  rcases pin.niveauTwo_paAlternative hp3 hNotExceptional hEmpty J hComplementary
      hJ i hi with hHomogeneous | hDifference
  · rw [hSumAt] at hHomogeneous
    omega
  · rw [hDifferenceAt, sub_zero] at hDifference
    let d := pin.pairedCarryDifference hEmpty (.niveauTwo J hComplementary) hJ
      (i - 1)
    have hpNonnegative : (0 : Int) ≤ p := by omega
    have huPositive : (0 : Int) < sigma.periodicU hf i := by omega
    have huUpper : (sigma.periodicU hf i : Int) ≤ p := by
      exact_mod_cast sigma.u_le (periodicIndex hf i)
    have hdPositive : (0 : Int) < d := by
      dsimp only [d]
      nlinarith
    have hdOne : d = 1 := by
      have hdAtLeast : (1 : Int) ≤ d := by omega
      have hdAtMost : d ≤ 1 := by
        by_contra hd
        have hdTwo : (2 : Int) ≤ d := by omega
        have hMul := mul_le_mul_of_nonneg_left hdTwo hpNonnegative
        dsimp only [d] at hMul
        nlinarith
      omega
    have huEq : (sigma.periodicU hf i : Int) = p := by
      simpa only [d, hdOne, mul_one] using hDifference
    exact ⟨by exact_mod_cast huEq, hdOne⟩

/-- In the niveau-one start-of-string subcase with preceding empty-profile
carry `-1`, the target selects the start and has coordinate one there. -/
theorem niveauOne_paStartNegativePredecessor
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈ compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod f) (hi : i ∈ J)
    (hBasePrev : pin.pinnedNiveauOneCarry ∅ hEmpty (i - 1) = -1)
    (hBaseAt : pin.pinnedNiveauOneCarry ∅ hEmpty i = 1)
    (hCarryAt : pin.pinnedNiveauOneCarry J hJ i = 1)
    (hu : 1 < sigma.u i) :
    sigma.u i = p ∧ i ∈ pin.niveauOneTarget J hJ ∧ sigma'.u i = 1 := by
  rcases pin.niveauOne_paStartDifference hp3 hNotExceptional hEmpty J hJ i hi
      hBaseAt hCarryAt hu with ⟨huEq, hDifferencePrev⟩
  have hDouble := pin.two_mul_pairedCarryDifference hEmpty (.niveauOne J) hJ
    (i - 1)
  simp only [sameNiveauCarry, baseCarryAt, hDifferencePrev, hBasePrev] at hDouble
  have hCarryPrev : pin.pinnedNiveauOneCarry J hJ (i - 1) = 1 := by omega
  have hEquation := pin.pinnedNiveauOneCarry_spec J hJ i
  by_cases hTarget : i ∈ pin.niveauOneTarget J hJ
  · simp [niveauOneCarryInput, Profile.sign, Profile.indicator, Profile.Contains,
      Profile.set, hi, hTarget, huEq, hCarryPrev, hCarryAt] at hEquation
    exact ⟨huEq, hTarget, by omega⟩
  · simp [niveauOneCarryInput, Profile.sign, Profile.indicator, Profile.Contains,
      Profile.set, hi, hTarget, huEq, hCarryPrev, hCarryAt] at hEquation
    have hu' : (0 : Int) ≤ sigma'.u i := by omega
    omega

/-- In the niveau-one start-of-string subcase with preceding empty-profile
carry zero, the target omits the start and has coordinate `p - 1` there. -/
theorem niveauOne_paStartZeroPredecessor
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈ compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod f) (hi : i ∈ J)
    (hBasePrev : pin.pinnedNiveauOneCarry ∅ hEmpty (i - 1) = 0)
    (hBaseAt : pin.pinnedNiveauOneCarry ∅ hEmpty i = 1)
    (hCarryAt : pin.pinnedNiveauOneCarry J hJ i = 1)
    (hu : 1 < sigma.u i) :
    sigma.u i = p ∧ i ∉ pin.niveauOneTarget J hJ ∧ sigma'.u i = p - 1 := by
  rcases pin.niveauOne_paStartDifference hp3 hNotExceptional hEmpty J hJ i hi
      hBaseAt hCarryAt hu with ⟨huEq, hDifferencePrev⟩
  have hDouble := pin.two_mul_pairedCarryDifference hEmpty (.niveauOne J) hJ
    (i - 1)
  simp only [sameNiveauCarry, baseCarryAt, hDifferencePrev, hBasePrev] at hDouble
  have hCarryPrev : pin.pinnedNiveauOneCarry J hJ (i - 1) = 2 := by omega
  have hEquation := pin.pinnedNiveauOneCarry_spec J hJ i
  by_cases hTarget : i ∈ pin.niveauOneTarget J hJ
  · simp [niveauOneCarryInput, Profile.sign, Profile.indicator, Profile.Contains,
      Profile.set, hi, hTarget, huEq, hCarryPrev, hCarryAt] at hEquation
    have hu' : (0 : Int) ≤ sigma'.u i := by omega
    omega
  · simp [niveauOneCarryInput, Profile.sign, Profile.indicator, Profile.Contains,
      Profile.set, hi, hTarget, huEq, hCarryPrev, hCarryAt] at hEquation
    exact ⟨huEq, hTarget, by omega⟩

/-- The doubled-index negative-predecessor start-of-string subcase. -/
theorem niveauTwo_paStartNegativePredecessor
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod (2 * f)) (hi : i ∈ J)
    (hBasePrev : pin.pinnedNiveauOneCarry ∅ hEmpty
      (periodicIndex hf (i - 1)) = -1)
    (hBaseAt : pin.pinnedNiveauOneCarry ∅ hEmpty (periodicIndex hf i) = 1)
    (hCarryAt : pin.pinnedNiveauTwoCarry J hComplementary hJ i = 1)
    (hu : 1 < sigma.periodicU hf i) :
    sigma.periodicU hf i = p ∧
      i ∈ pin.niveauTwoTarget J hComplementary hJ ∧
        sigma'.periodicU hf i = 1 := by
  rcases pin.niveauTwo_paStartDifference hp3 hNotExceptional hEmpty J
      hComplementary hJ i hi hBaseAt hCarryAt hu with ⟨huEq, hDifferencePrev⟩
  have hDouble := pin.two_mul_pairedCarryDifference hEmpty
    (.niveauTwo J hComplementary) hJ (i - 1)
  simp only [sameNiveauCarry, baseCarryAt, hDifferencePrev, hBasePrev] at hDouble
  have hCarryPrev :
      pin.pinnedNiveauTwoCarry J hComplementary hJ (i - 1) = 1 := by omega
  have hEquation := pin.pinnedNiveauTwoCarry_spec J hComplementary hJ i
  by_cases hTarget : i ∈ pin.niveauTwoTarget J hComplementary hJ
  · simp [niveauTwoCarryInput, Profile.sign, Profile.indicator, Profile.Contains,
      Profile.set, hi, hTarget, huEq, hCarryPrev, hCarryAt] at hEquation
    exact ⟨huEq, hTarget, by omega⟩
  · simp [niveauTwoCarryInput, Profile.sign, Profile.indicator, Profile.Contains,
      Profile.set, hi, hTarget, huEq, hCarryPrev, hCarryAt] at hEquation
    have hu' : (0 : Int) ≤ sigma'.periodicU hf i := by omega
    omega

/-- The doubled-index zero-predecessor start-of-string subcase. -/
theorem niveauTwo_paStartZeroPredecessor
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod (2 * f)) (hi : i ∈ J)
    (hBasePrev : pin.pinnedNiveauOneCarry ∅ hEmpty
      (periodicIndex hf (i - 1)) = 0)
    (hBaseAt : pin.pinnedNiveauOneCarry ∅ hEmpty (periodicIndex hf i) = 1)
    (hCarryAt : pin.pinnedNiveauTwoCarry J hComplementary hJ i = 1)
    (hu : 1 < sigma.periodicU hf i) :
    sigma.periodicU hf i = p ∧
      i ∉ pin.niveauTwoTarget J hComplementary hJ ∧
        sigma'.periodicU hf i = p - 1 := by
  rcases pin.niveauTwo_paStartDifference hp3 hNotExceptional hEmpty J
      hComplementary hJ i hi hBaseAt hCarryAt hu with ⟨huEq, hDifferencePrev⟩
  have hDouble := pin.two_mul_pairedCarryDifference hEmpty
    (.niveauTwo J hComplementary) hJ (i - 1)
  simp only [sameNiveauCarry, baseCarryAt, hDifferencePrev, hBasePrev] at hDouble
  have hCarryPrev :
      pin.pinnedNiveauTwoCarry J hComplementary hJ (i - 1) = 2 := by omega
  have hEquation := pin.pinnedNiveauTwoCarry_spec J hComplementary hJ i
  by_cases hTarget : i ∈ pin.niveauTwoTarget J hComplementary hJ
  · simp [niveauTwoCarryInput, Profile.sign, Profile.indicator, Profile.Contains,
      Profile.set, hi, hTarget, huEq, hCarryPrev, hCarryAt] at hEquation
    have hu' : (0 : Int) ≤ sigma'.periodicU hf i := by omega
    omega
  · simp [niveauTwoCarryInput, Profile.sign, Profile.indicator, Profile.Contains,
      Profile.set, hi, hTarget, huEq, hCarryPrev, hCarryAt] at hEquation
    exact ⟨huEq, hTarget, by omega⟩

/-- In the niveau-one zero-predecessor branch, toggling the initial index out
of the source profile produces a target profile which still omits that index.
The contrary target sign would give three distinct signed carries at the
preceding index, contradicting `lem:two-values`. -/
theorem niveauOne_paModifiedProfileTargetOmission
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hpOdd : Odd p)
    (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈ compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod f) (hi : i ∈ J)
    (hBasePrev : pin.pinnedNiveauOneCarry ∅ hEmpty (i - 1) = 0)
    (hBaseAt : pin.pinnedNiveauOneCarry ∅ hEmpty i = 1)
    (hCarryAt : pin.pinnedNiveauOneCarry J hJ i = 1)
    (hu : 1 < sigma.u i)
    (hJMinus : Profile.niveauOne (symmDiff J {i}) ∈
      compatibleProfiles hp hf chars sigma sigma') :
    i ∉ pin.niveauOneTarget (symmDiff J {i}) hJMinus := by
  classical
  letI : NeZero f := ⟨by omega⟩
  letI : NeZero (2 * f) := ⟨by omega⟩
  letI : Fact (1 < f) := ⟨by omega⟩
  have hiMinus : i ∉ symmDiff J {i} := by
    simp [Set.mem_symmDiff, hi]
  rcases pin.niveauOne_paStartZeroPredecessor hp3 hNotExceptional hEmpty J hJ i
      hi hBasePrev hBaseAt hCarryAt hu with ⟨huEq, _hiTarget, huTarget⟩
  have hDifferencePrev :=
    (pin.niveauOne_paStartDifference hp3 hNotExceptional hEmpty J hJ i hi
      hBaseAt hCarryAt hu).2
  have hDoubleJ := pin.two_mul_pairedCarryDifference hEmpty (.niveauOne J) hJ
    (i - 1)
  simp only [sameNiveauCarry, baseCarryAt, hDifferencePrev, hBasePrev] at hDoubleJ
  have hCarryJPrev : pin.pinnedNiveauOneCarry J hJ (i - 1) = 2 := by omega
  by_contra hiTargetMinus
  have hEquation := pin.pinnedNiveauOneCarry_spec (symmDiff J {i}) hJMinus i
  have hCarryBound : ∀ k,
      |pin.pinnedNiveauOneCarry (symmDiff J {i}) hJMinus k| ≤ 2 := by
    rcases pin.pinnedNiveauOneCarry_bound_or_exception hp3 (symmDiff J {i})
        hJMinus with hBound | hExceptional
    · exact hBound
    · exact False.elim (hNotExceptional hExceptional)
  have hParity := pin.pairedCarry_difference_even hEmpty
    (.niveauOne (symmDiff J {i})) hJMinus (i - 1)
  simp only [sameNiveauCarry, baseCarryAt, hBasePrev, sub_zero] at hParity
  have hPrevRange := abs_le.mp (hCarryBound (i - 1))
  have hAtRange := abs_le.mp (hCarryBound i)
  simp [niveauOneCarryInput, Profile.sign, Profile.indicator, Profile.Contains,
    Profile.set, hiMinus, hiTargetMinus, huEq, huTarget] at hEquation
  have hCarryMinusPrev :
      pin.pinnedNiveauOneCarry (symmDiff J {i}) hJMinus (i - 1) = -2 := by
    rcases hParity with ⟨k, hk⟩
    rcases hPrevRange with ⟨hPrevLower, hPrevUpper⟩
    rcases hAtRange with ⟨hAtLower, hAtUpper⟩
    interval_cases hPrev :
        pin.pinnedNiveauOneCarry (symmDiff J {i}) hJMinus (i - 1) <;>
      interval_cases hAt :
        pin.pinnedNiveauOneCarry (symmDiff J {i}) hJMinus i <;> omega
  let liftPrev : ZMod (2 * f) := ((i - 1).val : Nat)
  have hPeriodicLift : periodicIndex hf liftPrev = i - 1 := by
    dsimp only [liftPrev]
    rw [periodicIndex_natCast hf (i - 1).val (i - 1).val_lt]
    exact ZMod.natCast_zmod_val (i - 1)
  have hTwo := pin.signedPinnedCarries_atMostTwo hp3 hpOdd
    (.niveauOne ∅) (.niveauOne (symmDiff J {i})) (.niveauOne J)
    hEmpty hJMinus hJ liftPrev
  have hPredNe : i - 1 ≠ i := by
    intro hPredEq
    have hOneZero : (1 : ZMod f) = 0 := by
      calc
        1 = i - (i - 1) := by ring
        _ = i - i := by rw [hPredEq]
        _ = 0 := sub_self i
    have hVal := congrArg ZMod.val hOneZero
    simp at hVal
  by_cases hPrevJ : i - 1 ∈ J
  · have hPrevMinus : i - 1 ∈ symmDiff J {i} := by
      simp [Set.mem_symmDiff, hPrevJ, hPredNe]
    simp [signedPinnedCarryAt, hPeriodicLift, hBasePrev, hCarryMinusPrev,
      hCarryJPrev, Profile.sign, Profile.indicator, Profile.Contains,
      Profile.set, hPrevJ, hPrevMinus] at hTwo
  · have hPrevMinus : i - 1 ∉ symmDiff J {i} := by
      simp [Set.mem_symmDiff, hPrevJ, hPredNe]
    simp [signedPinnedCarryAt, hPeriodicLift, hBasePrev, hCarryMinusPrev,
      hCarryJPrev, Profile.sign, Profile.indicator, Profile.Contains,
      Profile.set, hPrevJ, hPrevMinus] at hTwo

/-- The doubled-index version of the modified-profile contradiction.  The
initial index is toggled together with its half-period translate, exactly as
in the manuscript's niveau-two symmetric-difference convention. -/
theorem niveauTwo_paModifiedProfileTargetOmission
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hpOdd : Odd p)
    (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ k, k ∈ J ↔ k + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod (2 * f)) (hi : i ∈ J)
    (hBasePrev : pin.pinnedNiveauOneCarry ∅ hEmpty
      (periodicIndex hf (i - 1)) = 0)
    (hBaseAt : pin.pinnedNiveauOneCarry ∅ hEmpty (periodicIndex hf i) = 1)
    (hCarryAt : pin.pinnedNiveauTwoCarry J hComplementary hJ i = 1)
    (hu : 1 < sigma.periodicU hf i)
    (hMinusComplementary : ∀ k,
      k ∈ symmDiff J (periodicIndexSet hf {periodicIndex hf i}) ↔
        k + f ∉ symmDiff J (periodicIndexSet hf {periodicIndex hf i}))
    (hJMinus : Profile.niveauTwo
        (symmDiff J (periodicIndexSet hf {periodicIndex hf i}))
        hMinusComplementary ∈ compatibleProfiles hp hf chars sigma sigma') :
    i ∉ pin.niveauTwoTarget
      (symmDiff J (periodicIndexSet hf {periodicIndex hf i}))
      hMinusComplementary hJMinus := by
  classical
  letI : NeZero f := ⟨by omega⟩
  letI : NeZero (2 * f) := ⟨by omega⟩
  letI : Fact (1 < f) := ⟨by omega⟩
  let JMinus : Set (ZMod (2 * f)) :=
    symmDiff J (periodicIndexSet hf {periodicIndex hf i})
  have hiPeriodic : i ∈ periodicIndexSet hf {periodicIndex hf i} := by
    simp [periodicIndexSet]
  have hiMinus : i ∉ JMinus := by
    simp [JMinus, Set.mem_symmDiff, hi, hiPeriodic]
  rcases pin.niveauTwo_paStartZeroPredecessor hp3 hNotExceptional hEmpty J
      hComplementary hJ i hi hBasePrev hBaseAt hCarryAt hu with
    ⟨huEq, _hiTarget, huTarget⟩
  have hDifferencePrev :=
    (pin.niveauTwo_paStartDifference hp3 hNotExceptional hEmpty J hComplementary
      hJ i hi hBaseAt hCarryAt hu).2
  have hDoubleJ := pin.two_mul_pairedCarryDifference hEmpty
    (.niveauTwo J hComplementary) hJ (i - 1)
  simp only [sameNiveauCarry, baseCarryAt, hDifferencePrev, hBasePrev] at hDoubleJ
  have hCarryJPrev :
      pin.pinnedNiveauTwoCarry J hComplementary hJ (i - 1) = 2 := by omega
  by_contra hiTargetMinus
  have hEquation := pin.pinnedNiveauTwoCarry_spec JMinus hMinusComplementary
    hJMinus i
  have hCarryBound : ∀ k,
      |pin.pinnedNiveauTwoCarry JMinus hMinusComplementary hJMinus k| ≤ 2 :=
    pin.pinnedNiveauTwoCarry_abs_le_two hp3 JMinus hMinusComplementary hJMinus
  have hParity := pin.pairedCarry_difference_even hEmpty
    (.niveauTwo JMinus hMinusComplementary) hJMinus (i - 1)
  simp only [sameNiveauCarry, baseCarryAt, hBasePrev, sub_zero] at hParity
  have hPrevRange := abs_le.mp (hCarryBound (i - 1))
  have hAtRange := abs_le.mp (hCarryBound i)
  simp [niveauTwoCarryInput, Profile.sign, Profile.indicator, Profile.Contains,
    Profile.set, JMinus, hiMinus, hiTargetMinus, huEq, huTarget] at hEquation
  have hCarryMinusPrev :
      pin.pinnedNiveauTwoCarry JMinus hMinusComplementary hJMinus (i - 1) = -2 := by
    rcases hParity with ⟨k, hk⟩
    rcases hPrevRange with ⟨hPrevLower, hPrevUpper⟩
    rcases hAtRange with ⟨hAtLower, hAtUpper⟩
    interval_cases hPrev :
        pin.pinnedNiveauTwoCarry JMinus hMinusComplementary hJMinus (i - 1) <;>
      interval_cases hAt :
        pin.pinnedNiveauTwoCarry JMinus hMinusComplementary hJMinus i <;> omega
  have hTwo := pin.signedPinnedCarries_atMostTwo hp3 hpOdd
    (.niveauOne ∅) (.niveauTwo JMinus hMinusComplementary)
    (.niveauTwo J hComplementary) hEmpty hJMinus hJ (i - 1)
  have hPeriodicPred : periodicIndex hf (i - 1) = periodicIndex hf i - 1 :=
    periodicIndex_sub_one hf i
  have hBasePrev' : pin.pinnedNiveauOneCarry ∅ hEmpty
      (periodicIndex hf i - 1) = 0 := by
    rw [← hPeriodicPred]
    exact hBasePrev
  have hPredPeriodicNe : periodicIndex hf (i - 1) ≠ periodicIndex hf i := by
    rw [hPeriodicPred]
    intro hPredEq
    have hOneZero : (1 : ZMod f) = 0 := by
      calc
        1 = periodicIndex hf i - (periodicIndex hf i - 1) := by ring
        _ = periodicIndex hf i - periodicIndex hf i := by rw [hPredEq]
        _ = 0 := sub_self _
    have hVal := congrArg ZMod.val hOneZero
    simp at hVal
  have hPrevNotPeriodic :
      i - 1 ∉ periodicIndexSet hf {periodicIndex hf i} := by
    simp [periodicIndexSet, hPredPeriodicNe]
  by_cases hPrevJ : i - 1 ∈ J
  · have hPrevMinus : i - 1 ∈ JMinus := by
      simp [JMinus, Set.mem_symmDiff, hPrevJ, hPrevNotPeriodic]
    simp [signedPinnedCarryAt, hPeriodicPred, hBasePrev', hCarryMinusPrev,
      hCarryJPrev, Profile.sign, Profile.indicator, Profile.Contains,
      Profile.set, hPrevJ, hPrevMinus] at hTwo
  · have hPrevMinus : i - 1 ∉ JMinus := by
      simp [JMinus, Set.mem_symmDiff, hPrevJ, hPrevNotPeriodic]
    simp [signedPinnedCarryAt, hPeriodicPred, hBasePrev', hCarryMinusPrev,
      hCarryJPrev, Profile.sign, Profile.indicator, Profile.Contains,
      Profile.set, hPrevJ, hPrevMinus] at hTwo

/-- If a niveau-one profile contains the initial coordinate of `mu_j` but
omits its successor, the selected profile sum loses exactly the initial
fundamental exponent. -/
theorem niveauOneProfileSum_mu_of_mem_not_mem
    {p f : Nat} (_hp : 1 ≤ p) (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (j : ZMod f) (valid : sigma.MuValid j)
    (J : Set (ZMod f)) (hj : j ∈ J) (hj1 : j + 1 ∉ J) :
    niveauOneProfileSum hf (sigma.mu hf j valid) J =
      niveauOneProfileSum hf sigma J - inversePower p f hf j := by
  rw [← translationExponent_niveauOne_indicator,
    ← translationExponent_niveauOne_indicator]
  have hsucc : j + 1 ≠ j := by
    intro h
    have hone : (1 : ZMod f) ≠ 0 := by
      rw [Ne, ZMod.one_eq_zero_iff]
      omega
    apply hone
    calc
      (1 : ZMod f) = (j + 1) - j := by ring
      _ = 0 := by rw [h]; simp
  have hpos : 1 ≤ sigma.u j := by
    have := valid.1
    omega
  have hfun :
      (fun i : ZMod f ↦ ((Profile.niveauOne J).indicator i : Int) *
        (((sigma.mu hf j valid).u i : Nat) : Int)) =
      (fun i : ZMod f ↦ ((Profile.niveauOne J).indicator i : Int) *
        (sigma.u i : Int)) +
      (fun i : ZMod f ↦ if i = j then -1 else 0) := by
    funext i
    by_cases hij : i = j
    · subst i
      simp only [PhantomWeight.mu, if_pos, Pi.add_apply]
      rw [Nat.cast_sub hpos, Nat.cast_one]
      simp [Profile.indicator, Profile.Contains, Profile.set, hj]
      ring
    · by_cases hij1 : i = j + 1
      · subst i
        simp [PhantomWeight.mu, Profile.indicator, Profile.Contains,
          Profile.set, hsucc, hj1, valid.2]
      · simp [PhantomWeight.mu, hij, hij1]
  rw [hfun, translationExponent_add,
    PhantomWeight.translationExponent_single]
  norm_num
  ring

/-- In the niveau-one zero-predecessor branch, the modified pinned profile
and the target profile obtained by toggling the initial coordinate have the
same left exponent as `mu_j(sigma)` and the original profile.  This is the
niveau-one instance of manuscript lines 1373--1377. -/
theorem niveauOne_paModifiedProfileExponentIdentity
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (j : ZMod f) (valid : sigma.MuValid j) (J : Set (ZMod f))
    (hj : j ∈ J) (hj1 : j + 1 ∉ J)
    (hJMinus : Profile.niveauOne (symmDiff J {j}) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hTargetOmit : j ∉ pin.niveauOneTarget (symmDiff J {j}) hJMinus)
    (hu : sigma.u j = p) (huTarget : sigma'.u j = p - 1) :
    profileLeftExponent hf (sigma.mu hf j valid) (.niveauOne J) =
      profileLeftExponent hf sigma'
        (.niveauOne (symmDiff
          (pin.niveauOneTarget (symmDiff J {j}) hJMinus) {j})) := by
  classical
  let JMinus : Set (ZMod f) := symmDiff J {j}
  let KMinus : Set (ZMod f) := pin.niveauOneTarget JMinus hJMinus
  have hPair : profileCharacterPair hp hf chars sigma (.niveauOne JMinus) =
      profileCharacterPair hp hf chars sigma' (.niveauOne KMinus) := by
    rw [← pin.niveauOneTarget_spec JMinus hJMinus]
    exact pin.target_pair_eq (.niveauOne JMinus) hJMinus
  have hCongr := niveauOneProfileSum_congr_left_of_pair_eq hp hf chars
    sigma sigma' JMinus KMinus hPair
  have hSourceSubset : ({j} : Set (ZMod f)) ⊆ J := by
    simpa using hj
  have hSourceToggle : niveauOneProfileSum hf sigma JMinus =
      niveauOneProfileSum hf sigma J - niveauOneProfileSum hf sigma {j} := by
    simpa only [JMinus] using
      niveauOneProfileSum_symmDiff_of_subset hf sigma J {j} hSourceSubset
  have hTargetDisjoint : Disjoint KMinus ({j} : Set (ZMod f)) := by
    apply Set.disjoint_left.mpr
    intro i hiK hij
    subst i
    apply hTargetOmit
    simpa only [KMinus, JMinus] using hiK
  have hTargetToggle :
      niveauOneProfileSum hf sigma' (symmDiff KMinus {j}) =
        niveauOneProfileSum hf sigma' KMinus +
          niveauOneProfileSum hf sigma' {j} :=
    niveauOneProfileSum_symmDiff_of_disjoint hf sigma' KMinus {j}
      hTargetDisjoint
  have hSourceSingle : niveauOneProfileSum hf sigma {j} =
      (p : ZMod (p ^ f - 1)) * inversePower p f hf j := by
    rw [← translationExponent_niveauOne_indicator]
    have hfun :
        (fun i : ZMod f ↦ ((Profile.niveauOne {j}).indicator i : Int) *
          (sigma.u i : Int)) =
        (fun i : ZMod f ↦ if i = j then (p : Int) else 0) := by
      funext i
      by_cases hij : i = j
      · subst i
        simp [Profile.indicator, Profile.Contains, Profile.set, hu]
      · simp [Profile.indicator, Profile.Contains, Profile.set, hij]
    rw [hfun, PhantomWeight.translationExponent_single]
    norm_num
  have hTargetSingle : niveauOneProfileSum hf sigma' {j} =
      ((p - 1 : Nat) : ZMod (p ^ f - 1)) * inversePower p f hf j := by
    rw [← translationExponent_niveauOne_indicator]
    have hfun :
        (fun i : ZMod f ↦ ((Profile.niveauOne {j}).indicator i : Int) *
          (sigma'.u i : Int)) =
        (fun i : ZMod f ↦ if i = j then ((p - 1 : Nat) : Int) else 0) := by
      funext i
      by_cases hij : i = j
      · subst i
        simp [Profile.indicator, Profile.Contains, Profile.set, huTarget]
      · simp [Profile.indicator, Profile.Contains, Profile.set, hij]
    rw [hfun, PhantomWeight.translationExponent_single]
    norm_num
  have hpCast : ((p - 1 : Nat) : ZMod (p ^ f - 1)) =
      (p : ZMod (p ^ f - 1)) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p)]
    norm_num
  have hMu := niveauOneProfileSum_mu_of_mem_not_mem
    (p := p) (f := f) (by omega) hf sigma j valid J hj hj1
  simp only [profileLeftExponent, CharacterExponent.niveauOne.injEq]
  change sigma.t + niveauOneProfileSum hf (sigma.mu hf j valid) J =
    sigma'.t + niveauOneProfileSum hf sigma' (symmDiff KMinus {j})
  rw [hSourceToggle, hSourceSingle] at hCongr
  rw [hMu, hTargetToggle, hTargetSingle, hpCast]
  linear_combination hCongr

/-- Toggling the periodic singleton out of a complementary niveau-two
profile removes its chosen lift and inserts its half-period translate. -/
theorem niveauTwoProfileSum_periodicSingletonToggle_of_mem
    {p f : Nat} (hf : 2 ≤ f) (sigma : PhantomWeight p f)
    (K : Set (ZMod (2 * f))) (hK : ∀ i, i ∈ K ↔ i + f ∉ K)
    (a : ZMod (2 * f)) (ha : a ∈ K) :
    niveauTwoProfileSum hf sigma
        (symmDiff K (periodicIndexSet hf {periodicIndex hf a})) =
      niveauTwoProfileSum hf sigma K -
        (sigma.periodicU hf a : ZMod (p ^ (2 * f) - 1)) *
          niveauTwoFundamentalExponent p f hf a +
        (sigma.periodicU hf a : ZMod (p ^ (2 * f) - 1)) *
          niveauTwoFundamentalExponent p f hf (a + f) := by
  classical
  let T : Set (ZMod (2 * f)) :=
    periodicIndexSet hf {periodicIndex hf a}
  have hTPeriodic (i : ZMod (2 * f)) : i ∈ T ↔ i + f ∈ T := by
    simp [T, periodicIndexSet, periodicIndex_add_half]
  have hToggle : ∀ i, i ∈ symmDiff K T ↔ i + f ∉ symmDiff K T := by
    intro i
    simp only [Set.mem_symmDiff]
    have hKi := hK i
    have hTi := hTPeriodic i
    tauto
  have hhalf : (f : ZMod (2 * f)) ≠ 0 := by
    intro hzero
    have hdiv : 2 * f ∣ f :=
      (ZMod.natCast_eq_zero_iff f (2 * f)).mp hzero
    have hle : 2 * f ≤ f := Nat.le_of_dvd (by omega) hdiv
    omega
  have hhalfSelf (i : ZMod (2 * f)) : i + f ≠ i := by
    intro h
    apply hhalf
    calc
      (f : ZMod (2 * f)) = (i + f) - i := by ring
      _ = 0 := by rw [h]; simp
  have haHalf : a + f ∉ K := (hK a).mp ha
  rw [← translationExponent_niveauTwo_indicator hf sigma
      (symmDiff K T) hToggle,
    ← translationExponent_niveauTwo_indicator hf sigma K hK]
  have hfun :
      (fun i : ZMod (2 * f) ↦
        ((Profile.niveauTwo (symmDiff K T) hToggle).indicator i : Int) *
          (sigma.periodicU hf i : Int)) =
      (fun i : ZMod (2 * f) ↦
        ((Profile.niveauTwo K hK).indicator i : Int) *
          (sigma.periodicU hf i : Int)) +
      (fun i : ZMod (2 * f) ↦
        if i = a then -(sigma.periodicU hf a : Int) else 0) +
      (fun i : ZMod (2 * f) ↦
        if i = a + f then (sigma.periodicU hf a : Int) else 0) := by
    funext i
    by_cases hia : i = a
    · subst i
      simp [Profile.indicator, Profile.Contains, Profile.set,
        Set.mem_symmDiff, T, periodicIndexSet_singleton, ha,
        Ne.symm (hhalfSelf a)]
    · by_cases hiaf : i = a + f
      · subst i
        simp [Profile.indicator, Profile.Contains, Profile.set,
          Set.mem_symmDiff, T, periodicIndexSet_singleton, haHalf,
          PhantomWeight.periodicU, periodicIndex_add_half, hia]
      · have hiT : i ∉ T := by
          dsimp only [T]
          rw [periodicIndexSet_singleton hf a]
          simp [hia, hiaf]
        have hiff : i ∈ symmDiff K T ↔ i ∈ K := by
          simp [Set.mem_symmDiff, hiT]
        simp only [Profile.indicator, Profile.Contains, Profile.set]
        by_cases hiK : i ∈ K
        · have hiToggle := hiff.mpr hiK
          simp [hiK, hiToggle, hia, hiaf]
        · have hiToggle : i ∉ symmDiff K T := fun h ↦ hiK (hiff.mp h)
          simp [hiK, hiToggle, hia, hiaf]
  rw [hfun, translationExponent_add, translationExponent_add,
    PhantomWeight.translationExponent_single,
    PhantomWeight.translationExponent_single]
  norm_num only [Int.cast_neg, Int.cast_natCast]
  simp only [niveauTwoFundamentalExponent]
  ring

/-- In the doubled negative-start branch of case (P.b), the target carrier
omits the chosen lift and hence contains its half-period translate. Toggling
the periodic singleton inserts the chosen lift and removes the translate,
giving the factor `1 - p^f` when the target coordinate is one. -/
theorem niveauTwo_pbPeriodicSingletonToggle
    {p f : Nat} (hf : 2 ≤ f) (sigma' : PhantomWeight p f)
    (K : Set (ZMod (2 * f))) (hK : ∀ i, i ∈ K ↔ i + f ∉ K)
    (a : ZMod (2 * f)) (ha : a ∉ K) (hu : sigma'.periodicU hf a = 1) :
    niveauTwoProfileSum hf sigma'
        (symmDiff K (periodicIndexSet hf {periodicIndex hf a})) =
      niveauTwoProfileSum hf sigma' K +
        niveauTwoFundamentalExponent p f hf a -
          niveauTwoFundamentalExponent p f hf (a + f) := by
  have hDouble : a + f + f = a := by
    calc
      a + f + f = a + (2 * f : Nat) := by
        push_cast
        ring
      _ = a := by simp
  have haHalf : a + f ∈ K := by
    apply (hK (a + f)).2
    simpa only [hDouble] using ha
  have huHalf : sigma'.periodicU hf (a + f) = 1 := by
    rw [PhantomWeight.periodicU, periodicIndex_add_half]
    simpa only [PhantomWeight.periodicU] using hu
  have hToggle := niveauTwoProfileSum_periodicSingletonToggle_of_mem hf sigma'
    K hK (a + f) haHalf
  rw [periodicIndex_add_half, huHalf, hDouble] at hToggle
  norm_num at hToggle ⊢
  linear_combination hToggle

/-- If a complementary niveau-two profile contains a chosen lift of the
initial coordinate of `mu_j` but omits its successor, the operation decreases
the contribution at that lift and increases the contribution at the
half-period translate of the successor. -/
theorem niveauTwoProfileSum_mu_of_mem_not_mem
    {p f : Nat} (_hp : 1 ≤ p) (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (a : ZMod (2 * f))
    (valid : sigma.MuValid (periodicIndex hf a))
    (J : Set (ZMod (2 * f))) (hJ : ∀ i, i ∈ J ↔ i + f ∉ J)
    (ha : a ∈ J) (ha1 : a + 1 ∉ J) :
    niveauTwoProfileSum hf
        (sigma.mu hf (periodicIndex hf a) valid) J =
      niveauTwoProfileSum hf sigma J -
        niveauTwoFundamentalExponent p f hf a +
        (p : ZMod (p ^ (2 * f) - 1)) *
          niveauTwoFundamentalExponent p f hf (a + 1 + f) := by
  have hperiodicSucc :
      periodicIndex hf (a + 1) = periodicIndex hf a + 1 := by
    rw [periodicIndex_eq_castHom, periodicIndex_eq_castHom, map_add, map_one]
  have hsucc : periodicIndex hf a + 1 ≠ periodicIndex hf a := by
    intro h
    have hone : (1 : ZMod f) ≠ 0 := by
      rw [Ne, ZMod.one_eq_zero_iff]
      omega
    apply hone
    calc
      (1 : ZMod f) = (periodicIndex hf a + 1) - periodicIndex hf a := by ring
      _ = 0 := by rw [h]; simp
  have honeDouble : (1 : ZMod (2 * f)) ≠ 0 := by
    rw [Ne, ZMod.one_eq_zero_iff]
    omega
  have hsuccDouble : a + 1 ≠ a := by
    intro h
    apply honeDouble
    calc
      (1 : ZMod (2 * f)) = (a + 1) - a := by ring
      _ = 0 := by rw [h]; simp
  have haHalf : a + f ∉ J := (hJ a).mp ha
  have ha1Half : a + 1 + f ∈ J := by
    by_contra h
    exact ha1 ((hJ (a + 1)).mpr h)
  have hhalf : (f : ZMod (2 * f)) ≠ 0 := by
    intro hzero
    have hdiv : 2 * f ∣ f :=
      (ZMod.natCast_eq_zero_iff f (2 * f)).mp hzero
    have hle : 2 * f ≤ f := Nat.le_of_dvd (by omega) hdiv
    omega
  have hhalfSelf (i : ZMod (2 * f)) : i + f ≠ i := by
    intro h
    apply hhalf
    calc
      (f : ZMod (2 * f)) = (i + f) - i := by ring
      _ = 0 := by rw [h]; simp
  have haNeSuccHalf : a ≠ a + 1 + f := by
    intro h
    apply hsucc
    calc
      periodicIndex hf a + 1 = periodicIndex hf (a + 1) :=
        hperiodicSucc.symm
      _ = periodicIndex hf (a + 1 + f) :=
        (periodicIndex_add_half hf (a + 1)).symm
      _ = periodicIndex hf a := by rw [← h]
  rw [← translationExponent_niveauTwo_indicator hf
      (sigma.mu hf (periodicIndex hf a) valid) J hJ,
    ← translationExponent_niveauTwo_indicator hf sigma J hJ]
  have hpos : 1 ≤ sigma.u (periodicIndex hf a) := by
    have := valid.1
    omega
  have hfun :
      (fun i : ZMod (2 * f) ↦
        ((Profile.niveauTwo J hJ).indicator i : Int) *
          (((sigma.mu hf (periodicIndex hf a) valid).periodicU hf i : Nat) : Int)) =
      (fun i : ZMod (2 * f) ↦
        ((Profile.niveauTwo J hJ).indicator i : Int) *
          (sigma.periodicU hf i : Int)) +
      (fun i : ZMod (2 * f) ↦ if i = a then (-1 : Int) else 0) +
      (fun i : ZMod (2 * f) ↦
        if i = a + 1 + f then (p : Int) else 0) := by
    funext i
    by_cases hi : periodicIndex hf i = periodicIndex hf a
    · rcases (periodicIndex_eq_iff_eq_or_eq_add_half hf i a).mp hi with rfl | rfl
      · simp only [PhantomWeight.periodicU, PhantomWeight.mu, if_pos,
          Pi.add_apply]
        rw [Nat.cast_sub hpos, Nat.cast_one]
        simp [Profile.indicator, Profile.Contains, Profile.set, ha,
          haNeSuccHalf]
        ring
      · have hne1 : a + f ≠ a + 1 + f := by
          intro h
          apply hsuccDouble
          calc
            a + 1 = (a + 1 + f) - f := by ring
            _ = (a + f) - f := by rw [h]
            _ = a := by ring
        simp [Profile.indicator, Profile.Contains, Profile.set, haHalf,
          hhalfSelf, hne1]
    · by_cases hi1 : periodicIndex hf i = periodicIndex hf (a + 1)
      · rcases (periodicIndex_eq_iff_eq_or_eq_add_half hf i (a + 1)).mp hi1 with
          rfl | rfl
        · simp [PhantomWeight.periodicU, PhantomWeight.mu,
            hperiodicSucc, hsucc, Profile.indicator, Profile.Contains,
            Profile.set, ha1, valid.2, hsuccDouble,
            Ne.symm (hhalfSelf (a + 1))]
        · have hne0 : a + 1 + f ≠ a := by
            intro h
            exact haNeSuccHalf h.symm
          simp [PhantomWeight.periodicU, PhantomWeight.mu,
            hi1, hperiodicSucc, hsucc, Profile.indicator,
            Profile.Contains, Profile.set, ha1Half, valid.2, hne0]
      · have hia : i ≠ a := fun h ↦ hi (h ▸ rfl)
        have hia1f : i ≠ a + 1 + f := by
          intro h
          apply hi1
          rw [h, periodicIndex_add_half]
        have hi1' : periodicIndex hf i ≠ periodicIndex hf a + 1 := by
          rw [← hperiodicSucc]
          exact hi1
        simp [PhantomWeight.periodicU, PhantomWeight.mu, hi,
          hi1', hia, hia1f]
  rw [hfun, translationExponent_add, translationExponent_add,
    PhantomWeight.translationExponent_single,
    PhantomWeight.translationExponent_single]
  norm_num only [Int.cast_neg, Int.cast_one, Int.cast_natCast]
  simp only [niveauTwoFundamentalExponent]
  ring

/-- In the niveau-two zero-predecessor branch, periodic toggling of the
modified pinned target gives exactly the left exponent of `mu_j(sigma)` at
the original profile.  This is the doubled-index instance of manuscript
lines 1373--1377. -/
theorem niveauTwo_paModifiedProfileExponentIdentity
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (a : ZMod (2 * f))
    (valid : sigma.MuValid (periodicIndex hf a))
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (ha : a ∈ J) (ha1 : a + 1 ∉ J)
    (hMinusComplementary : ∀ i,
      i ∈ symmDiff J (periodicIndexSet hf {periodicIndex hf a}) ↔
        i + f ∉ symmDiff J (periodicIndexSet hf {periodicIndex hf a}))
    (hJMinus : Profile.niveauTwo
        (symmDiff J (periodicIndexSet hf {periodicIndex hf a}))
        hMinusComplementary ∈ compatibleProfiles hp hf chars sigma sigma')
    (hTargetOmit : a ∉ pin.niveauTwoTarget
      (symmDiff J (periodicIndexSet hf {periodicIndex hf a}))
      hMinusComplementary hJMinus)
    (hu : sigma.periodicU hf a = p)
    (huTarget : sigma'.periodicU hf a = p - 1) :
    profileLeftExponent hf
        (sigma.mu hf (periodicIndex hf a) valid)
        (.niveauTwo J hComplementary) =
      profileLeftExponent hf sigma'
        ((Profile.niveauTwo
          (pin.niveauTwoTarget
            (symmDiff J (periodicIndexSet hf {periodicIndex hf a}))
            hMinusComplementary hJMinus)
          (pin.niveauTwoTarget_complementary
            (symmDiff J (periodicIndexSet hf {periodicIndex hf a}))
            hMinusComplementary hJMinus)).periodicSymmDiff hf
              {periodicIndex hf a}) := by
  classical
  let JMinus : Set (ZMod (2 * f)) :=
    symmDiff J (periodicIndexSet hf {periodicIndex hf a})
  let KMinus : Set (ZMod (2 * f)) :=
    pin.niveauTwoTarget JMinus hMinusComplementary hJMinus
  let hKMinus : ∀ i, i ∈ KMinus ↔ i + f ∉ KMinus :=
    pin.niveauTwoTarget_complementary JMinus hMinusComplementary hJMinus
  have hPair :
      profileCharacterPair hp hf chars sigma
          (.niveauTwo JMinus hMinusComplementary) =
        profileCharacterPair hp hf chars sigma'
          (.niveauTwo KMinus hKMinus) := by
    rw [← pin.niveauTwoTarget_spec JMinus hMinusComplementary hJMinus]
    exact pin.target_pair_eq (.niveauTwo JMinus hMinusComplementary) hJMinus
  have hCongr := niveauTwoProfileSum_congr_left_of_pair_eq hp hf chars
    sigma sigma' JMinus KMinus hMinusComplementary hKMinus hPair
  have haTargetHalf : a + f ∈ KMinus := by
    by_contra h
    apply hTargetOmit
    change a ∈ KMinus
    exact (hKMinus a).mpr h
  have hSourceToggle :=
    niveauTwoProfileSum_periodicSingletonToggle_of_mem hf sigma J
      hComplementary a ha
  change niveauTwoProfileSum hf sigma JMinus = _ at hSourceToggle
  have hTargetToggle :=
    niveauTwoProfileSum_periodicSingletonToggle_of_mem hf sigma' KMinus
      hKMinus (a + f) haTargetHalf
  have hTwiceHalf : a + (f : ZMod (2 * f)) + f = a := by
    calc
      a + (f : ZMod (2 * f)) + f = a + (2 * f : Nat) := by
        push_cast
        ring
      _ = a := by simp
  have hTargetPeriodic :
      periodicIndex hf (a + (f : ZMod (2 * f))) = periodicIndex hf a :=
    periodicIndex_add_half hf a
  rw [hTargetPeriodic, hTwiceHalf] at hTargetToggle
  simp only [PhantomWeight.periodicU, hTargetPeriodic] at hTargetToggle
  rw [hu] at hSourceToggle
  have huTargetBase : sigma'.u (periodicIndex hf a) = p - 1 := by
    simpa only [PhantomWeight.periodicU] using huTarget
  rw [huTargetBase] at hTargetToggle
  have hpCast : ((p - 1 : Nat) : ZMod (p ^ (2 * f) - 1)) =
      (p : ZMod (p ^ (2 * f) - 1)) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p)]
    norm_num
  rw [hpCast] at hTargetToggle
  have hRecurrence :
      (p : ZMod (p ^ (2 * f) - 1)) *
          niveauTwoFundamentalExponent p f hf (a + 1 + f) =
        niveauTwoFundamentalExponent p f hf (a + f) := by
    have hrec := inversePower_succ p (2 * f) (by omega : 1 ≤ p)
      (by omega) (a + f)
    rw [show a + f + 1 = a + 1 + f by ring] at hrec
    simpa only [niveauTwoFundamentalExponent] using hrec
  have hMu := niveauTwoProfileSum_mu_of_mem_not_mem
    (p := p) (f := f) (by omega) hf sigma a valid J hComplementary ha ha1
  rw [hRecurrence] at hMu
  simp only [profileLeftExponent, Profile.periodicSymmDiff,
    CharacterExponent.niveauTwo.injEq]
  change liftQPlusOne p f sigma.t +
      niveauTwoProfileSum hf
        (sigma.mu hf (periodicIndex hf a) valid) J =
    liftQPlusOne p f sigma'.t +
      niveauTwoProfileSum hf sigma'
        (symmDiff KMinus (periodicIndexSet hf {periodicIndex hf a}))
  rw [hMu, hTargetToggle]
  linear_combination hCongr - hSourceToggle

/-- The case-(P.a) carry equation at a niveau-one coordinate where the
source coordinate vanishes. -/
-- KLSposet.Pinning.niveauOne_paCarryEquation formalizes \label{eq:Pa-carry} in poset.tex.
theorem niveauOne_paCarryEquation
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈
      compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod f) (hu : sigma.u i = 0) :
    (Profile.niveauOne (pin.niveauOneTarget J hJ)).sign i *
        (sigma'.u i : Int) =
      (p : Int) * pin.pinnedNiveauOneCarry J hJ (i - 1) -
        pin.pinnedNiveauOneCarry J hJ i := by
  have hCarry := pin.pinnedNiveauOneCarry_spec J hJ i
  simp only [niveauOneCarryInput, hu, Nat.cast_zero, mul_zero, sub_zero] at hCarry
  exact hCarry

/-- The case-(P.a) carry equation at a niveau-two coordinate where the
periodic source coordinate vanishes. -/
-- KLSposet.Pinning.niveauTwo_paCarryEquation formalizes \label{eq:Pa-carry} in poset.tex.
theorem niveauTwo_paCarryEquation
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod (2 * f)) (hu : sigma.periodicU hf i = 0) :
    (Profile.niveauTwo (pin.niveauTwoTarget J hComplementary hJ)
          (pin.niveauTwoTarget_complementary J hComplementary hJ)).sign i *
        (sigma'.periodicU hf i : Int) =
      (p : Int) * pin.pinnedNiveauTwoCarry J hComplementary hJ (i - 1) -
        pin.pinnedNiveauTwoCarry J hComplementary hJ i := by
  have hCarry := pin.pinnedNiveauTwoCarry_spec J hComplementary hJ i
  simp only [niveauTwoCarryInput, hu, Nat.cast_zero, mul_zero, sub_zero] at hCarry
  exact hCarry

/-- For a compatible niveau-one profile in case (P.b), the signed target
coordinates on the positive interval telescope from the initial carry to the
terminal carry. With endpoint carries `1` and `0`, their weighted sum is the
initial inverse power appearing in the manuscript. -/
theorem niveauOne_pbSignedIntervalWeightedSum
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈
      compatibleProfiles hp hf chars sigma sigma')
    (j : ZMod f) (hLength : length + 1 < f)
    (hSourceZero : ∀ k, k ≤ length →
      sigma.u (j + (k + 1 : Nat)) = 0)
    (hStart : pin.pinnedNiveauOneCarry J hJ j = 1)
    (hEnd : pin.pinnedNiveauOneCarry J hJ
      (j + (length + 1 : Nat)) = 0) :
    translationExponent p f hf (fun i ↦
        (↑(paCyclicInterval j length) : Set (ZMod f)).indicator
          (fun _ ↦ (1 : Int)) i *
            ((Profile.niveauOne (pin.niveauOneTarget J hJ)).sign i *
              (sigma'.u i : Int))) =
      inversePower p f hf j := by
  rw [translationExponent_paCyclicInterval hf j hLength]
  calc
    (∑ k ∈ Finset.range (length + 1),
        (↑((Profile.niveauOne (pin.niveauOneTarget J hJ)).sign
            (j + ((k + 1 : Nat) : ZMod f)) *
              (sigma'.u (j + ((k + 1 : Nat) : ZMod f)) : Int)) :
            ZMod (p ^ f - 1)) *
          inversePower p f hf (j + ((k + 1 : Nat) : ZMod f))) =
      ∑ k ∈ Finset.range (length + 1),
        (↑((p : Int) * pin.pinnedNiveauOneCarry J hJ
              (j + ((k : Nat) : ZMod f)) -
            pin.pinnedNiveauOneCarry J hJ
              (j + ((k + 1 : Nat) : ZMod f))) : ZMod (p ^ f - 1)) *
          inversePower p f hf (j + ((k + 1 : Nat) : ZMod f)) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hEquation := pin.niveauOne_paCarryEquation J hJ
        (j + ((k + 1 : Nat) : ZMod f))
        (hSourceZero k (by
          have hk' := Finset.mem_range.mp hk
          omega))
      have hPred : j + ((k + 1 : Nat) : ZMod f) - 1 =
          j + ((k : Nat) : ZMod f) := by
        push_cast
        ring
      rw [hPred] at hEquation
      rw [hEquation]
    _ = (pin.pinnedNiveauOneCarry J hJ j : ZMod (p ^ f - 1)) *
          inversePower p f hf j -
        (pin.pinnedNiveauOneCarry J hJ
            (j + (length + 1 : Nat)) : ZMod (p ^ f - 1)) *
          inversePower p f hf (j + (length + 1 : Nat)) := by
      simpa only [Nat.cast_zero, add_zero] using
        pbCarryIntervalWeightedSum (by omega : 1 ≤ p) hf j
          (fun k ↦ pin.pinnedNiveauOneCarry J hJ (j + (k : Nat)))
    _ = inversePower p f hf j := by
      rw [hStart, hEnd]
      norm_num

/-- The doubled-index signed case-(P.b) interval telescope with arbitrary
endpoint carries.  This form can be applied both to a chosen lift and to its
half-period translate. -/
theorem niveauTwo_pbSignedIntervalWeightedSum_eq_endpoints
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (a : ZMod (2 * f)) (hLength : length + 1 < 2 * f)
    (hSourceZero : ∀ k, k ≤ length →
      sigma.periodicU hf (a + (k + 1 : Nat)) = 0) :
    translationExponent p (2 * f) (by omega) (fun i ↦
        (↑(paCyclicInterval a length) : Set (ZMod (2 * f))).indicator
          (fun _ ↦ (1 : Int)) i *
            ((Profile.niveauTwo
                (pin.niveauTwoTarget J hComplementary hJ)
                (pin.niveauTwoTarget_complementary J hComplementary hJ)).sign i *
              (sigma'.periodicU hf i : Int))) =
      (pin.pinnedNiveauTwoCarry J hComplementary hJ a :
          ZMod (p ^ (2 * f) - 1)) *
          niveauTwoFundamentalExponent p f hf a -
        (pin.pinnedNiveauTwoCarry J hComplementary hJ
            (a + (length + 1 : Nat)) : ZMod (p ^ (2 * f) - 1)) *
          niveauTwoFundamentalExponent p f hf
            (a + (length + 1 : Nat)) := by
  rw [translationExponent_paCyclicInterval (by omega : 2 ≤ 2 * f) a hLength]
  calc
    (∑ k ∈ Finset.range (length + 1),
        (↑((Profile.niveauTwo
              (pin.niveauTwoTarget J hComplementary hJ)
              (pin.niveauTwoTarget_complementary J hComplementary hJ)).sign
            (a + ((k + 1 : Nat) : ZMod (2 * f))) *
              (sigma'.periodicU hf
                (a + ((k + 1 : Nat) : ZMod (2 * f))) : Int)) :
            ZMod (p ^ (2 * f) - 1)) *
          inversePower p (2 * f) (by omega)
            (a + ((k + 1 : Nat) : ZMod (2 * f)))) =
      ∑ k ∈ Finset.range (length + 1),
        (↑((p : Int) * pin.pinnedNiveauTwoCarry J hComplementary hJ
              (a + ((k : Nat) : ZMod (2 * f))) -
            pin.pinnedNiveauTwoCarry J hComplementary hJ
              (a + ((k + 1 : Nat) : ZMod (2 * f)))) :
            ZMod (p ^ (2 * f) - 1)) *
          inversePower p (2 * f) (by omega)
            (a + ((k + 1 : Nat) : ZMod (2 * f))) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hEquation := pin.niveauTwo_paCarryEquation J hComplementary hJ
        (a + ((k + 1 : Nat) : ZMod (2 * f)))
        (hSourceZero k (by
          have hk' := Finset.mem_range.mp hk
          omega))
      have hPred : a + ((k + 1 : Nat) : ZMod (2 * f)) - 1 =
          a + ((k : Nat) : ZMod (2 * f)) := by
        push_cast
        ring
      rw [hPred] at hEquation
      rw [hEquation]
    _ = (pin.pinnedNiveauTwoCarry J hComplementary hJ a :
            ZMod (p ^ (2 * f) - 1)) *
          inversePower p (2 * f) (by omega) a -
        (pin.pinnedNiveauTwoCarry J hComplementary hJ
            (a + (length + 1 : Nat)) : ZMod (p ^ (2 * f) - 1)) *
          inversePower p (2 * f) (by omega)
            (a + (length + 1 : Nat)) := by
      simpa only [Nat.cast_zero, add_zero] using
        pbCarryIntervalWeightedSum (by omega : 1 ≤ p)
          (by omega : 2 ≤ 2 * f) a
          (fun k ↦ pin.pinnedNiveauTwoCarry J hComplementary hJ
            (a + (k : Nat)))
    _ = _ := by simp only [niveauTwoFundamentalExponent]

/-- The doubled-index analogue of the signed case-(P.b) interval telescope
on one chosen lift. The periodic toggle will combine this contribution with
the half-period lift. -/
theorem niveauTwo_pbSignedIntervalWeightedSum
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (a : ZMod (2 * f)) (hLength : length + 1 < 2 * f)
    (hSourceZero : ∀ k, k ≤ length →
      sigma.periodicU hf (a + (k + 1 : Nat)) = 0)
    (hStart : pin.pinnedNiveauTwoCarry J hComplementary hJ a = 1)
    (hEnd : pin.pinnedNiveauTwoCarry J hComplementary hJ
      (a + (length + 1 : Nat)) = 0) :
    translationExponent p (2 * f) (by omega) (fun i ↦
        (↑(paCyclicInterval a length) : Set (ZMod (2 * f))).indicator
          (fun _ ↦ (1 : Int)) i *
            ((Profile.niveauTwo
                (pin.niveauTwoTarget J hComplementary hJ)
                (pin.niveauTwoTarget_complementary J hComplementary hJ)).sign i *
              (sigma'.periodicU hf i : Int))) =
      niveauTwoFundamentalExponent p f hf a := by
  rw [pin.niveauTwo_pbSignedIntervalWeightedSum_eq_endpoints J
    hComplementary hJ a hLength hSourceZero, hStart, hEnd]
  norm_num

/-- Toggling the full periodic extension of the positive case-(P.b) interval
adds the chosen-lift contribution and subtracts its half-period translate.
This is the niveau-two factor `(1 - q) p^{-j}`. -/
theorem niveauTwo_pbSignedPeriodicIntervalWeightedSum
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (a : ZMod (2 * f)) (hLength : length + 1 < f)
    (hSourceZero : ∀ k, k ≤ length →
      sigma.periodicU hf (a + (k + 1 : Nat)) = 0)
    (hStart : pin.pinnedNiveauTwoCarry J hComplementary hJ a = 1)
    (hEnd : pin.pinnedNiveauTwoCarry J hComplementary hJ
      (a + (length + 1 : Nat)) = 0) :
    translationExponent p (2 * f) (by omega) (fun i ↦
        (periodicIndexSet hf
            (↑(paCyclicInterval (periodicIndex hf a) length) :
              Set (ZMod f))).indicator (fun _ ↦ (1 : Int)) i *
          (Profile.niveauTwo (pin.niveauTwoTarget J hComplementary hJ)
              (pin.niveauTwoTarget_complementary J hComplementary hJ)).sign i *
            (sigma'.periodicU hf i : Int)) =
      niveauTwoFundamentalExponent p f hf a -
        niveauTwoFundamentalExponent p f hf (a + f) := by
  classical
  let K : Set (ZMod (2 * f)) := pin.niveauTwoTarget J hComplementary hJ
  let hK : ∀ i, i ∈ K ↔ i + f ∉ K :=
    pin.niveauTwoTarget_complementary J hComplementary hJ
  let T : Set (ZMod (2 * f)) := ↑(paCyclicInterval a length)
  let Tf : Set (ZMod (2 * f)) :=
    ↑(paCyclicInterval (a + (f : ZMod (2 * f))) length)
  have hPeriodic : periodicIndexSet hf
        (↑(paCyclicInterval (periodicIndex hf a) length) : Set (ZMod f)) =
      T ∪ Tf := by
    simpa only [T, Tf] using periodicIndexSet_paCyclicInterval hf a
  have hDisjoint : Disjoint T Tf := by
    simpa only [T, Tf] using paCyclicInterval_disjoint_add_half a hLength
  have hFirst := pin.niveauTwo_pbSignedIntervalWeightedSum J hComplementary
    hJ a (by omega : length + 1 < 2 * f) hSourceZero hStart hEnd
  have hAnti := niveauTwoCarryEquation_antiPeriodic hp hf sigma sigma' J K
    hComplementary hK (pin.pinnedNiveauTwoCarry_spec J hComplementary hJ)
  have hStartHalf : pin.pinnedNiveauTwoCarry J hComplementary hJ (a + f) = -1 := by
    rw [hAnti a, hStart]
  have hEndHalf : pin.pinnedNiveauTwoCarry J hComplementary hJ
      (a + f + (length + 1 : Nat)) = 0 := by
    have hIndex : a + f + (length + 1 : Nat) =
        a + (length + 1 : Nat) + f := by
      push_cast
      ring
    rw [hIndex, hAnti (a + (length + 1 : Nat)), hEnd]
    norm_num
  have hSourceZeroHalf : ∀ k, k ≤ length →
      sigma.periodicU hf (a + f + (k + 1 : Nat)) = 0 := by
    intro k hk
    have hIndex : a + f + (k + 1 : Nat) = a + (k + 1 : Nat) + f := by
      push_cast
      ring
    rw [hIndex, PhantomWeight.periodicU, periodicIndex_add_half]
    simpa only [PhantomWeight.periodicU] using hSourceZero k hk
  have hHalf := pin.niveauTwo_pbSignedIntervalWeightedSum_eq_endpoints J
    hComplementary hJ (a + f) (by omega : length + 1 < 2 * f)
    hSourceZeroHalf
  rw [hStartHalf, hEndHalf] at hHalf
  norm_num at hHalf
  have hfun :
      (fun i : ZMod (2 * f) ↦
        ((T ∪ Tf).indicator (fun _ ↦ (1 : Int)) i) *
          (Profile.niveauTwo K hK).sign i *
            (sigma'.periodicU hf i : Int)) =
        (fun i : ZMod (2 * f) ↦
          T.indicator (fun _ ↦ (1 : Int)) i *
            ((Profile.niveauTwo K hK).sign i *
              (sigma'.periodicU hf i : Int))) +
        (fun i : ZMod (2 * f) ↦
          Tf.indicator (fun _ ↦ (1 : Int)) i *
            ((Profile.niveauTwo K hK).sign i *
              (sigma'.periodicU hf i : Int))) := by
    funext i
    by_cases hiT : i ∈ T
    · have hiTf : i ∉ Tf := fun hi ↦ Set.disjoint_left.mp hDisjoint hiT hi
      simp [Set.indicator, hiT, hiTf]
    · by_cases hiTf : i ∈ Tf <;> simp [Set.indicator, hiT, hiTf]
  rw [hPeriodic, hfun, translationExponent_add]
  change _ = _ at hFirst hHalf ⊢
  rw [hFirst, hHalf]
  ring

/-- On the interior of the positive string in case (P.a), consecutive unit
carries force the target coordinate to be `p - 1` and the target profile to
have positive sign there. -/
theorem niveauOne_paInteriorTargetCoordinate
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈
      compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod f) (hu : sigma.u i = 0)
    (hxPrev : pin.pinnedNiveauOneCarry J hJ (i - 1) = 1)
    (hx : pin.pinnedNiveauOneCarry J hJ i = 1) :
    (Profile.niveauOne (pin.niveauOneTarget J hJ)).sign i = 1 ∧
      sigma'.u i = p - 1 := by
  have hEquation := pin.niveauOne_paCarryEquation J hJ i hu
  rw [hxPrev, hx] at hEquation
  by_cases hi : i ∈ pin.niveauOneTarget J hJ
  · simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hi]
      at hEquation
    omega
  · simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hi]
      at hEquation ⊢
    omega

/-- The niveau-two version of the interior target-coordinate calculation in
case (P.a). -/
theorem niveauTwo_paInteriorTargetCoordinate
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod (2 * f)) (hu : sigma.periodicU hf i = 0)
    (hxPrev : pin.pinnedNiveauTwoCarry J hComplementary hJ (i - 1) = 1)
    (hx : pin.pinnedNiveauTwoCarry J hComplementary hJ i = 1) :
    (Profile.niveauTwo (pin.niveauTwoTarget J hComplementary hJ)
          (pin.niveauTwoTarget_complementary J hComplementary hJ)).sign i = 1 ∧
      sigma'.periodicU hf i = p - 1 := by
  have hEquation := pin.niveauTwo_paCarryEquation J hComplementary hJ i hu
  rw [hxPrev, hx] at hEquation
  by_cases hi : i ∈ pin.niveauTwoTarget J hComplementary hJ
  · simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hi]
      at hEquation
    omega
  · simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hi]
      at hEquation ⊢
    omega

/-- At the first zero carry after the positive string in case (P.a), a
preceding unit carry forces target coordinate `p` and positive target sign. -/
theorem niveauOne_paEndpointTargetCoordinate
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈
      compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod f) (hu : sigma.u i = 0)
    (hxPrev : pin.pinnedNiveauOneCarry J hJ (i - 1) = 1)
    (hx : pin.pinnedNiveauOneCarry J hJ i = 0) :
    (Profile.niveauOne (pin.niveauOneTarget J hJ)).sign i = 1 ∧
      sigma'.u i = p := by
  have hCarry := pin.pinnedNiveauOneCarry_spec J hJ i
  simp only [niveauOneCarryInput, hu, Nat.cast_zero, mul_zero, sub_zero,
    hxPrev, hx] at hCarry
  by_cases hi : i ∈ pin.niveauOneTarget J hJ
  · simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hi]
      at hCarry
    omega
  · simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hi]
      at hCarry ⊢
    omega

/-- The niveau-two version of the endpoint target-coordinate calculation in
case (P.a). -/
theorem niveauTwo_paEndpointTargetCoordinate
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod (2 * f)) (hu : sigma.periodicU hf i = 0)
    (hxPrev : pin.pinnedNiveauTwoCarry J hComplementary hJ (i - 1) = 1)
    (hx : pin.pinnedNiveauTwoCarry J hComplementary hJ i = 0) :
    (Profile.niveauTwo (pin.niveauTwoTarget J hComplementary hJ)
          (pin.niveauTwoTarget_complementary J hComplementary hJ)).sign i = 1 ∧
      sigma'.periodicU hf i = p := by
  have hCarry := pin.pinnedNiveauTwoCarry_spec J hComplementary hJ i
  simp only [niveauTwoCarryInput, hu, Nat.cast_zero, mul_zero, sub_zero,
    hxPrev, hx] at hCarry
  by_cases hi : i ∈ pin.niveauTwoTarget J hComplementary hJ
  · simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hi]
      at hCarry
    omega
  · simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hi]
      at hCarry ⊢
    omega

/-- Along the positive carry string in case (P.a), every compatible
niveau-one profile has one of the manuscript's two constant-sign patterns;
equivalently, its target carrier either avoids or contains the whole string. -/
theorem niveauOne_paPositiveStringDichotomy
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈ compatibleProfiles hp hf chars sigma sigma')
    (j : ZMod f) (length : Nat)
    (hBaseOne : ∀ k, k ≤ length →
      pin.pinnedNiveauOneCarry ∅ hEmpty (j + (k : ZMod f)) = 1)
    (hBaseEnd : pin.pinnedNiveauOneCarry ∅ hEmpty
      (j + (length + 1 : Nat)) = 0)
    (hSourceZero : ∀ k, 1 ≤ k → k ≤ length + 1 →
      sigma.u (j + (k : ZMod f)) = 0) :
    ((∀ k, k ≤ length →
        pin.pinnedNiveauOneCarry J hJ (j + (k : ZMod f)) = 1) ∧
        (∀ k, 1 ≤ k → k ≤ length + 1 →
          j + (k : ZMod f) ∉ pin.niveauOneTarget J hJ) ∧
        pin.pinnedNiveauOneCarry J hJ
          (j + (length + 1 : Nat)) = 0) ∨
      ((∀ k, k ≤ length →
        pin.pinnedNiveauOneCarry J hJ (j + (k : ZMod f)) = -1) ∧
        (∀ k, 1 ≤ k → k ≤ length + 1 →
          j + (k : ZMod f) ∈ pin.niveauOneTarget J hJ) ∧
        pin.pinnedNiveauOneCarry J hJ
          (j + (length + 1 : Nat)) = 0) := by
  let index : Nat → ZMod f := fun k ↦ j + (k : ZMod f)
  let x : Nat → Int := fun k ↦ pin.pinnedNiveauOneCarry J hJ (index k)
  let epsilon : Nat → Int := fun k ↦
    (Profile.niveauOne (pin.niveauOneTarget J hJ)).sign (index k)
  have hPredIndex : ∀ k, 1 ≤ k → index k - 1 = index (k - 1) := by
    intro k hk
    have hkSplit : k = (k - 1) + 1 := by omega
    have hCast : (k : ZMod f) = ((k - 1 : Nat) : ZMod f) + 1 := by
      conv_lhs => rw [hkSplit]
      rw [Nat.cast_add, Nat.cast_one]
    change j + (k : ZMod f) - 1 = j + ((k - 1 : Nat) : ZMod f)
    rw [hCast]
    ring
  have hTargetInterior : ∀ k, 1 ≤ k → k ≤ length →
      sigma'.u (index k) = p - 1 := by
    intro k hkPositive hkLength
    have hPrev : pin.pinnedNiveauOneCarry ∅ hEmpty (index k - 1) = 1 := by
      rw [hPredIndex k hkPositive]
      exact hBaseOne (k - 1) (by omega)
    exact (pin.niveauOne_paInteriorTargetCoordinate ∅ hEmpty (index k)
      (hSourceZero k hkPositive (by omega)) hPrev
      (hBaseOne k hkLength)).2
  have hTargetEndpoint : sigma'.u (index (length + 1)) = p := by
    have hPrev : pin.pinnedNiveauOneCarry ∅ hEmpty
        (index (length + 1) - 1) = 1 := by
      rw [hPredIndex (length + 1) (by omega)]
      simpa only [Nat.add_sub_cancel] using hBaseOne length (by omega)
    exact (pin.niveauOne_paEndpointTargetCoordinate ∅ hEmpty
      (index (length + 1)) (hSourceZero (length + 1) (by omega) (by omega))
      hPrev (by simpa only [index] using hBaseEnd)).2
  have hCarryBound : ∀ i, |pin.pinnedNiveauOneCarry J hJ i| ≤ 2 :=
    (pin.pinnedNiveauOneCarry_bound_or_exception hp3 J hJ).resolve_right
      hNotExceptional
  have hEpsilon : ∀ k, 1 ≤ k → k ≤ length + 1 →
      epsilon k = 1 ∨ epsilon k = -1 := by
    intro k _hkPositive _hkEnd
    by_cases hk : index k ∈ pin.niveauOneTarget J hJ
    · right
      simp [epsilon, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hk]
    · left
      simp [epsilon, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hk]
  have hXBound : ∀ k, k ≤ length + 1 → |x k| ≤ 2 := by
    intro k _hk
    exact hCarryBound (index k)
  have hXOdd : ∀ k, k ≤ length → Odd (x k) := by
    intro k hk
    have hParity := pin.pairedCarry_difference_even hEmpty (.niveauOne J) hJ
      (index k)
    simp only [sameNiveauCarry, baseCarryAt] at hParity
    have hBaseAt : pin.pinnedNiveauOneCarry ∅ hEmpty (index k) = 1 := by
      simpa only [index] using hBaseOne k hk
    rw [hBaseAt] at hParity
    change Odd (pin.pinnedNiveauOneCarry J hJ (index k))
    rcases hParity with ⟨r, hr⟩
    exact ⟨r, by omega⟩
  have hXEndEven : Even (x (length + 1)) := by
    have hParity := pin.pairedCarry_difference_even hEmpty (.niveauOne J) hJ
      (index (length + 1))
    simp only [sameNiveauCarry, baseCarryAt] at hParity
    rw [show pin.pinnedNiveauOneCarry ∅ hEmpty (index (length + 1)) = 0 by
      simpa only [index] using hBaseEnd] at hParity
    change Even (pin.pinnedNiveauOneCarry J hJ (index (length + 1)))
    simpa only [sub_zero] using hParity
  have hInterior : ∀ k, 1 ≤ k → k ≤ length →
      epsilon k * ((p - 1 : Nat) : Int) =
        (p : Int) * x (k - 1) - x k := by
    intro k hkPositive hkLength
    have hEquation := pin.niveauOne_paCarryEquation J hJ (index k)
      (hSourceZero k hkPositive (by omega))
    rw [hTargetInterior k hkPositive hkLength, hPredIndex k hkPositive]
      at hEquation
    simpa only [epsilon, x] using hEquation
  have hEndpoint : epsilon (length + 1) * (p : Int) =
      (p : Int) * x length - x (length + 1) := by
    have hEquation := pin.niveauOne_paCarryEquation J hJ (index (length + 1))
      (hSourceZero (length + 1) (by omega) (by omega))
    rw [hTargetEndpoint, hPredIndex (length + 1) (by omega)] at hEquation
    simpa only [Nat.add_sub_cancel, epsilon, x] using hEquation
  rcases paPositiveStringDichotomy hp3 x epsilon hEpsilon hXBound hXOdd
      hXEndEven hInterior hEndpoint with hPositive | hNegative
  · left
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      simpa only [x, index] using hPositive.1 k hk
    · intro k hkPositive hkEnd
      have hSign := hPositive.2.1 k hkPositive hkEnd
      by_contra hk
      simp [epsilon, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set] at hSign
      exact hSign hk
    · simpa only [x, index] using hPositive.2.2
  · right
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      simpa only [x, index] using hNegative.1 k hk
    · intro k hkPositive hkEnd
      have hSign := hNegative.2.1 k hkPositive hkEnd
      by_contra hk
      simp [epsilon, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set] at hSign
      exact hk hSign
    · simpa only [x, index] using hNegative.2.2

/-- The doubled-index version of the case-(P.a) positive-string dichotomy.
The empty niveau-one carry is interpreted periodically, as in the manuscript's
comparison with a niveau-two profile. -/
theorem niveauTwo_paPositiveStringDichotomy
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (j : ZMod (2 * f)) (length : Nat)
    (hBaseOne : ∀ k, k ≤ length →
      pin.pinnedNiveauOneCarry ∅ hEmpty
        (periodicIndex hf (j + (k : ZMod (2 * f)))) = 1)
    (hBaseEnd : pin.pinnedNiveauOneCarry ∅ hEmpty
      (periodicIndex hf (j + (length + 1 : Nat))) = 0)
    (hSourceZero : ∀ k, 1 ≤ k → k ≤ length + 1 →
      sigma.periodicU hf (j + (k : ZMod (2 * f))) = 0) :
    ((∀ k, k ≤ length →
        pin.pinnedNiveauTwoCarry J hComplementary hJ
          (j + (k : ZMod (2 * f))) = 1) ∧
        (∀ k, 1 ≤ k → k ≤ length + 1 →
          j + (k : ZMod (2 * f)) ∉
            pin.niveauTwoTarget J hComplementary hJ) ∧
        pin.pinnedNiveauTwoCarry J hComplementary hJ
          (j + (length + 1 : Nat)) = 0) ∨
      ((∀ k, k ≤ length →
        pin.pinnedNiveauTwoCarry J hComplementary hJ
          (j + (k : ZMod (2 * f))) = -1) ∧
        (∀ k, 1 ≤ k → k ≤ length + 1 →
          j + (k : ZMod (2 * f)) ∈
            pin.niveauTwoTarget J hComplementary hJ) ∧
        pin.pinnedNiveauTwoCarry J hComplementary hJ
          (j + (length + 1 : Nat)) = 0) := by
  let index : Nat → ZMod (2 * f) := fun k ↦ j + (k : ZMod (2 * f))
  let x : Nat → Int := fun k ↦
    pin.pinnedNiveauTwoCarry J hComplementary hJ (index k)
  let epsilon : Nat → Int := fun k ↦
    (Profile.niveauTwo (pin.niveauTwoTarget J hComplementary hJ)
      (pin.niveauTwoTarget_complementary J hComplementary hJ)).sign (index k)
  have hPredIndex : ∀ k, 1 ≤ k → index k - 1 = index (k - 1) := by
    intro k hk
    have hkSplit : k = (k - 1) + 1 := by omega
    have hCast : (k : ZMod (2 * f)) =
        ((k - 1 : Nat) : ZMod (2 * f)) + 1 := by
      conv_lhs => rw [hkSplit]
      rw [Nat.cast_add, Nat.cast_one]
    change j + (k : ZMod (2 * f)) - 1 =
      j + ((k - 1 : Nat) : ZMod (2 * f))
    rw [hCast]
    ring
  have hTargetInterior : ∀ k, 1 ≤ k → k ≤ length →
      sigma'.periodicU hf (index k) = p - 1 := by
    intro k hkPositive hkLength
    have hPrev : pin.pinnedNiveauOneCarry ∅ hEmpty
        (periodicIndex hf (index k) - 1) = 1 := by
      rw [← periodicIndex_sub_one hf, hPredIndex k hkPositive]
      exact hBaseOne (k - 1) (by omega)
    have hTarget := pin.niveauOne_paInteriorTargetCoordinate ∅ hEmpty
      (periodicIndex hf (index k))
      (by simpa only [PhantomWeight.periodicU] using
        hSourceZero k hkPositive (by omega))
      hPrev (hBaseOne k hkLength)
    simpa only [PhantomWeight.periodicU] using hTarget.2
  have hTargetEndpoint : sigma'.periodicU hf (index (length + 1)) = p := by
    have hPrev : pin.pinnedNiveauOneCarry ∅ hEmpty
        (periodicIndex hf (index (length + 1)) - 1) = 1 := by
      rw [← periodicIndex_sub_one hf, hPredIndex (length + 1) (by omega)]
      simpa only [Nat.add_sub_cancel] using hBaseOne length (by omega)
    have hTarget := pin.niveauOne_paEndpointTargetCoordinate ∅ hEmpty
      (periodicIndex hf (index (length + 1)))
      (by simpa only [PhantomWeight.periodicU] using
        hSourceZero (length + 1) (by omega) (by omega))
      hPrev (by simpa only [index] using hBaseEnd)
    simpa only [PhantomWeight.periodicU] using hTarget.2
  have hCarryBound : ∀ i,
      |pin.pinnedNiveauTwoCarry J hComplementary hJ i| ≤ 2 :=
    pin.pinnedNiveauTwoCarry_abs_le_two hp3 J hComplementary hJ
  have hEpsilon : ∀ k, 1 ≤ k → k ≤ length + 1 →
      epsilon k = 1 ∨ epsilon k = -1 := by
    intro k _hkPositive _hkEnd
    by_cases hk : index k ∈ pin.niveauTwoTarget J hComplementary hJ
    · right
      simp [epsilon, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hk]
    · left
      simp [epsilon, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hk]
  have hXBound : ∀ k, k ≤ length + 1 → |x k| ≤ 2 := by
    intro k _hk
    exact hCarryBound (index k)
  have hXOdd : ∀ k, k ≤ length → Odd (x k) := by
    intro k hk
    have hParity := pin.pairedCarry_difference_even hEmpty
      (.niveauTwo J hComplementary) hJ (index k)
    simp only [sameNiveauCarry, baseCarryAt] at hParity
    have hBaseAt : pin.pinnedNiveauOneCarry ∅ hEmpty
        (periodicIndex hf (index k)) = 1 := hBaseOne k hk
    rw [hBaseAt] at hParity
    change Odd (pin.pinnedNiveauTwoCarry J hComplementary hJ (index k))
    rcases hParity with ⟨r, hr⟩
    exact ⟨r, by omega⟩
  have hXEndEven : Even (x (length + 1)) := by
    have hParity := pin.pairedCarry_difference_even hEmpty
      (.niveauTwo J hComplementary) hJ (index (length + 1))
    simp only [sameNiveauCarry, baseCarryAt] at hParity
    rw [show pin.pinnedNiveauOneCarry ∅ hEmpty
        (periodicIndex hf (index (length + 1))) = 0 by
      simpa only [index] using hBaseEnd] at hParity
    change Even (pin.pinnedNiveauTwoCarry J hComplementary hJ
      (index (length + 1)))
    simpa only [sub_zero] using hParity
  have hInterior : ∀ k, 1 ≤ k → k ≤ length →
      epsilon k * ((p - 1 : Nat) : Int) =
        (p : Int) * x (k - 1) - x k := by
    intro k hkPositive hkLength
    have hEquation := pin.niveauTwo_paCarryEquation J hComplementary hJ
      (index k) (hSourceZero k hkPositive (by omega))
    rw [hTargetInterior k hkPositive hkLength, hPredIndex k hkPositive]
      at hEquation
    simpa only [epsilon, x] using hEquation
  have hEndpoint : epsilon (length + 1) * (p : Int) =
      (p : Int) * x length - x (length + 1) := by
    have hEquation := pin.niveauTwo_paCarryEquation J hComplementary hJ
      (index (length + 1))
      (hSourceZero (length + 1) (by omega) (by omega))
    rw [hTargetEndpoint, hPredIndex (length + 1) (by omega)] at hEquation
    simpa only [Nat.add_sub_cancel, epsilon, x] using hEquation
  rcases paPositiveStringDichotomy hp3 x epsilon hEpsilon hXBound hXOdd
      hXEndEven hInterior hEndpoint with hPositive | hNegative
  · left
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      simpa only [x, index] using hPositive.1 k hk
    · intro k hkPositive hkEnd
      have hSign := hPositive.2.1 k hkPositive hkEnd
      by_contra hk
      simp [epsilon, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set] at hSign
      exact hSign hk
    · simpa only [x, index] using hPositive.2.2
  · right
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      simpa only [x, index] using hNegative.1 k hk
    · intro k hkPositive hkEnd
      have hSign := hNegative.2.1 k hkPositive hkEnd
      by_contra hk
      simp [epsilon, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set] at hSign
      exact hk hSign
    · simpa only [x, index] using hNegative.2.2

/-- For every niveau-one profile in the nontrivial row for `mu_j`, the
case-(P.a) hypotheses construct a niveau-one target profile with the same
left exponent.  This assembles the interval and modified-profile branches of
the manuscript proof. -/
theorem niveauOne_paHardProfileExponentWitness
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hpOdd : Odd p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (j : ZMod f) (length : Nat)
    (hBasePrev : pin.pinnedNiveauOneCarry ∅
      (niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
        hsubset ∅) (j - 1) ≤ 0)
    (hBaseOne : ∀ k, k ≤ length →
      pin.pinnedNiveauOneCarry ∅
        (niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
          hsubset ∅) (j + (k : ZMod f)) = 1)
    (hBaseEnd : pin.pinnedNiveauOneCarry ∅
      (niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
        hsubset ∅) (j + (length + 1 : Nat)) = 0)
    (hSourceZero : ∀ k, 1 ≤ k → k ≤ length + 1 →
      sigma.u (j + (k : ZMod f)) = 0)
    (hu : 1 < sigma.u j)
    (J : Set (ZMod f)) (hj : j ∈ J) (hj1 : j + 1 ∉ J) :
    ∃ K : Profile f,
      profileLeftExponent hf
          (sigma.mu hf j ⟨by omega, by
            simpa using hSourceZero 1 (by omega) (by omega)⟩)
          (.niveauOne J) =
        profileLeftExponent hf sigma' K := by
  classical
  let hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma' :=
    niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
      hsubset ∅
  let valid : sigma.MuValid j :=
    ⟨by omega, by simpa using hSourceZero 1 (by omega) (by omega)⟩
  have hZeroSucc : sigma.u (j + 1) = 0 :=
    by simpa using hSourceZero 1 (by omega) (by omega)
  have hNoncritical :
      sigma' ≠ PhantomWeight.critical p f sigma'.t :=
    pin.zero_source_and_zero_emptyCarry_target_not_critical hp3 hsubset hEmpty
      (j + 1) (j + (length + 1 : Nat)) hZeroSucc hBaseEnd sigma'.t
  have hCompatible (L : Profile f) :
      L ∈ compatibleProfiles hp hf chars sigma sigma' :=
    mem_compatibleProfiles_of_subset_of_ne_critical hp3 hf chars sigma sigma'
      hsubset hNoncritical L
  have hJ : Profile.niveauOne J ∈
      compatibleProfiles hp hf chars sigma sigma' := hCompatible _
  have hNotExceptional : ¬ ExceptionalCarryPair sigma sigma' := by
    intro hExceptional
    rcases hExceptional with ⟨rfl, huAll, huAll', ht⟩
    exact (exceptionalSemisimpleCharacterSets_incomparable hf chars sigma
      sigma' huAll huAll' ht).1 hsubset
  have hLength : length + 1 < f :=
    paPositiveString_length_lt_period hf j
      (pin.pinnedNiveauOneCarry ∅ hEmpty) hBaseOne hBaseEnd
  have hInterior : ∀ k, k < length →
      sigma'.u (j + (k + 1 : Nat)) = p - 1 := by
    intro k hk
    have hPredIndex : j + (k + 1 : Nat) - 1 = j + (k : ZMod f) := by
      push_cast
      ring
    exact (pin.niveauOne_paInteriorTargetCoordinate ∅ hEmpty
      (j + (k + 1 : Nat)) (hSourceZero (k + 1) (by omega) (by omega))
      (by rw [hPredIndex]; exact hBaseOne k (by omega))
      (hBaseOne (k + 1) (by omega))).2
  have hEndpoint : sigma'.u (j + (length + 1 : Nat)) = p := by
    have hPredIndex : j + (length + 1 : Nat) - 1 =
        j + (length : ZMod f) := by
      push_cast
      ring
    exact (pin.niveauOne_paEndpointTargetCoordinate ∅ hEmpty
      (j + (length + 1 : Nat))
      (hSourceZero (length + 1) (by omega) (by omega))
      (by rw [hPredIndex]; exact hBaseOne length (by omega)) hBaseEnd).2
  rcases pin.niveauOne_paPositiveStringDichotomy hp3 hNotExceptional hEmpty
      J hJ j length hBaseOne hBaseEnd hSourceZero with
    hPositive | hNegative
  · have hCarryAt : pin.pinnedNiveauOneCarry J hJ j = 1 :=
      by simpa using hPositive.1 0 (by omega)
    have hBaseBound :
        |pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1)| ≤ 2 := by
      rcases pin.pinnedNiveauOneCarry_bound_or_exception hp3 ∅ hEmpty with
        hBound | hExceptional
      · exact hBound (j - 1)
      · exact False.elim (hNotExceptional hExceptional)
    have hBaseNotNegTwo :
        pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) ≠ -2 := by
      have hForbidden := (pin.emptyCarry_forbidden_patterns hp3 hEmpty).2.2
        (j - 1)
      intro hNegTwo
      have hNextPositive :
          0 < pin.pinnedNiveauOneCarry ∅ hEmpty ((j - 1) + 1) := by
        have hAt : pin.pinnedNiveauOneCarry ∅ hEmpty j = 1 := by
          simpa using hBaseOne 0 (by omega)
        simpa using (show 0 < pin.pinnedNiveauOneCarry ∅ hEmpty j by omega)
      exact hForbidden hNegTwo hNextPositive
    have hBaseCases :
        pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) = -1 ∨
          pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) = 0 := by
      have hRange := abs_le.mp hBaseBound
      omega
    rcases hBaseCases with hBaseNegative | hBaseZero
    · rcases pin.niveauOne_paStartNegativePredecessor hp3 hNotExceptional
          hEmpty J hJ j hj hBaseNegative
          (by simpa using hBaseOne 0 (by omega)) hCarryAt hu with
        ⟨huEq, hjTarget, huTarget⟩
      let K : Set (ZMod f) := pin.niveauOneTarget J hJ
      have hPair : profileCharacterPair hp hf chars sigma (.niveauOne J) =
          profileCharacterPair hp hf chars sigma' (.niveauOne K) := by
        rw [← pin.niveauOneTarget_spec J hJ]
        exact pin.target_pair_eq (.niveauOne J) hJ
      have hCongr := niveauOneProfileSum_congr_left_of_pair_eq hp hf chars
        sigma sigma' J K hPair
      have hSingleton : niveauOneProfileSum hf sigma' {j} =
          inversePower p f hf j := by
        rw [← translationExponent_niveauOne_indicator]
        have hfun :
            (fun i : ZMod f ↦ ((Profile.niveauOne {j}).indicator i : Int) *
              (sigma'.u i : Int)) =
            (fun i : ZMod f ↦ if i = j then (1 : Int) else 0) := by
          funext i
          by_cases hij : i = j
          · subst i
            simp [Profile.indicator, Profile.Contains, Profile.set, huTarget]
          · simp [Profile.indicator, Profile.Contains, Profile.set, hij]
        rw [hfun, PhantomWeight.translationExponent_single]
        norm_num
      have hSubset : ({j} : Set (ZMod f)) ⊆ K := by
        intro i hi
        simpa only [Set.mem_singleton_iff] using hi ▸ hjTarget
      have hToggle := niveauOneProfileSum_symmDiff_of_subset hf sigma' K {j}
        hSubset
      have hMu := niveauOneProfileSum_mu_of_mem_not_mem
        (p := p) (f := f) (by omega) hf sigma j valid J hj hj1
      refine ⟨.niveauOne (symmDiff K {j}), ?_⟩
      simp only [profileLeftExponent, CharacterExponent.niveauOne.injEq]
      change sigma.t + niveauOneProfileSum hf (sigma.mu hf j valid) J =
        sigma'.t + niveauOneProfileSum hf sigma' (symmDiff K {j})
      rw [hMu, hToggle, hSingleton]
      linear_combination hCongr
    · let JMinus : Set (ZMod f) := symmDiff J {j}
      have hJMinus : Profile.niveauOne JMinus ∈
          compatibleProfiles hp hf chars sigma sigma' := hCompatible _
      have hTargetOmit := pin.niveauOne_paModifiedProfileTargetOmission hp3
        hpOdd hNotExceptional hEmpty J hJ j hj hBaseZero
        (by simpa using hBaseOne 0 (by omega)) hCarryAt hu hJMinus
      rcases pin.niveauOne_paStartZeroPredecessor hp3 hNotExceptional hEmpty
          J hJ j hj hBaseZero (by simpa using hBaseOne 0 (by omega))
          hCarryAt hu with
        ⟨huEq, _hjTarget, huTarget⟩
      refine ⟨.niveauOne (symmDiff (pin.niveauOneTarget JMinus hJMinus) {j}), ?_⟩
      exact pin.niveauOne_paModifiedProfileExponentIdentity j valid J hj hj1
        hJMinus hTargetOmit huEq huTarget
  · let K : Set (ZMod f) := pin.niveauOneTarget J hJ
    let T : Set (ZMod f) :=
      ↑(paCyclicInterval j length)
    have hSubsetT : T ⊆ K := by
      intro i hi
      have hi' : i ∈ paCyclicInterval j length := hi
      rcases Finset.mem_image.mp hi' with ⟨k, hk, rfl⟩
      exact hNegative.2.1 (k + 1) (by omega)
        (by have := Finset.mem_range.mp hk; omega)
    have hPair : profileCharacterPair hp hf chars sigma (.niveauOne J) =
        profileCharacterPair hp hf chars sigma' (.niveauOne K) := by
      rw [← pin.niveauOneTarget_spec J hJ]
      exact pin.target_pair_eq (.niveauOne J) hJ
    have hCongr := niveauOneProfileSum_congr_left_of_pair_eq hp hf chars
      sigma sigma' J K hPair
    have hToggle :=
      niveauOneProfileSum_symmDiff_paCyclicInterval_of_subset
        (p := p) (f := f) (length := length) (by omega) hf sigma' j K
        hLength hInterior hEndpoint hSubsetT
    have hMu := niveauOneProfileSum_mu_of_mem_not_mem
      (p := p) (f := f) (by omega) hf sigma j valid J hj hj1
    refine ⟨.niveauOne (symmDiff K T), ?_⟩
    simp only [profileLeftExponent, CharacterExponent.niveauOne.injEq]
    change sigma.t + niveauOneProfileSum hf (sigma.mu hf j valid) J =
      sigma'.t + niveauOneProfileSum hf sigma' (symmDiff K T)
    rw [hMu, hToggle]
    linear_combination hCongr

/-- For every niveau-two profile in the nontrivial row for `mu_j`, the
case-(P.a) hypotheses construct a target profile with the same left exponent.
The periodic symmetric differences simultaneously toggle the chosen lift and
its half-period translate. -/
theorem niveauTwo_paHardProfileExponentWitness
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hpOdd : Odd p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (j : ZMod (2 * f)) (length : Nat)
    (hBasePrev : pin.pinnedNiveauOneCarry ∅
      (niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
        hsubset ∅) (periodicIndex hf (j - 1)) ≤ 0)
    (hBaseOne : ∀ k, k ≤ length →
      pin.pinnedNiveauOneCarry ∅
        (niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
          hsubset ∅)
        (periodicIndex hf (j + (k : ZMod (2 * f)))) = 1)
    (hBaseEnd : pin.pinnedNiveauOneCarry ∅
      (niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
        hsubset ∅)
      (periodicIndex hf (j + (length + 1 : Nat))) = 0)
    (hSourceZero : ∀ k, 1 ≤ k → k ≤ length + 1 →
      sigma.periodicU hf (j + (k : ZMod (2 * f))) = 0)
    (hu : 1 < sigma.periodicU hf j)
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hj : j ∈ J) (hj1 : j + 1 ∉ J) :
    ∃ K : Profile f,
      profileLeftExponent hf
          (sigma.mu hf (periodicIndex hf j) ⟨by
            have hu' : 1 < sigma.u (periodicIndex hf j) := by
              simpa only [PhantomWeight.periodicU] using hu
            omega, by
            simpa only [PhantomWeight.periodicU, periodicIndex_eq_castHom,
              Nat.cast_one, map_add, map_one] using
                hSourceZero 1 (by omega) (by omega)⟩)
          (.niveauTwo J hComplementary) =
        profileLeftExponent hf sigma' K := by
  classical
  let hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma' :=
    niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
      hsubset ∅
  let valid : sigma.MuValid (periodicIndex hf j) :=
    ⟨by
      have hu' : 1 < sigma.u (periodicIndex hf j) := by
        simpa only [PhantomWeight.periodicU] using hu
      omega, by
      simpa only [PhantomWeight.periodicU, periodicIndex_eq_castHom,
        Nat.cast_one, map_add, map_one] using
          hSourceZero 1 (by omega) (by omega)⟩
  have hZeroSucc : sigma.u (periodicIndex hf (j + 1)) = 0 := by
    simpa only [PhantomWeight.periodicU, Nat.cast_one] using
      hSourceZero 1 (by omega) (by omega)
  have hNoncritical :
      sigma' ≠ PhantomWeight.critical p f sigma'.t :=
    pin.zero_source_and_zero_emptyCarry_target_not_critical hp3 hsubset hEmpty
      (periodicIndex hf (j + 1))
      (periodicIndex hf (j + (length + 1 : Nat))) hZeroSucc hBaseEnd sigma'.t
  have hCompatible (L : Profile f) :
      L ∈ compatibleProfiles hp hf chars sigma sigma' :=
    mem_compatibleProfiles_of_subset_of_ne_critical hp3 hf chars sigma sigma'
      hsubset hNoncritical L
  have hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma' := hCompatible _
  have hNotExceptional : ¬ ExceptionalCarryPair sigma sigma' := by
    intro hExceptional
    rcases hExceptional with ⟨rfl, huAll, huAll', ht⟩
    exact (exceptionalSemisimpleCharacterSets_incomparable hf chars sigma
      sigma' huAll huAll' ht).1 hsubset
  have hLength : length + 1 < f := by
    apply paPositiveString_length_lt_period hf (periodicIndex hf j)
      (pin.pinnedNiveauOneCarry ∅ hEmpty)
    · intro k hk
      simpa only [periodicIndex_eq_castHom, map_add, map_natCast] using
        hBaseOne k hk
    · simpa only [periodicIndex_eq_castHom, map_add, map_natCast] using hBaseEnd
  have hInterior : ∀ k, k < length →
      sigma'.periodicU hf (j + (k + 1 : Nat)) = p - 1 := by
    intro k hk
    have hPredIndex : periodicIndex hf (j + (k + 1 : Nat)) - 1 =
        periodicIndex hf (j + (k : ZMod (2 * f))) := by
      rw [← periodicIndex_sub_one hf]
      congr 1
      push_cast
      ring
    have hTarget := pin.niveauOne_paInteriorTargetCoordinate ∅ hEmpty
      (periodicIndex hf (j + (k + 1 : Nat)))
      (by simpa only [PhantomWeight.periodicU] using
        hSourceZero (k + 1) (by omega) (by omega))
      (by rw [hPredIndex]; exact hBaseOne k (by omega))
      (hBaseOne (k + 1) (by omega))
    simpa only [PhantomWeight.periodicU] using hTarget.2
  have hEndpoint :
      sigma'.periodicU hf (j + (length + 1 : Nat)) = p := by
    have hPredIndex : periodicIndex hf (j + (length + 1 : Nat)) - 1 =
        periodicIndex hf (j + (length : ZMod (2 * f))) := by
      rw [← periodicIndex_sub_one hf]
      congr 1
      push_cast
      ring
    have hTarget := pin.niveauOne_paEndpointTargetCoordinate ∅ hEmpty
      (periodicIndex hf (j + (length + 1 : Nat)))
      (by simpa only [PhantomWeight.periodicU] using
        hSourceZero (length + 1) (by omega) (by omega))
      (by rw [hPredIndex]; exact hBaseOne length (by omega)) hBaseEnd
    simpa only [PhantomWeight.periodicU] using hTarget.2
  rcases pin.niveauTwo_paPositiveStringDichotomy hp3 hEmpty J hComplementary
      hJ j length hBaseOne hBaseEnd hSourceZero with hPositive | hNegative
  · have hCarryAt :
        pin.pinnedNiveauTwoCarry J hComplementary hJ j = 1 :=
      by simpa using hPositive.1 0 (by omega)
    have hBaseBound :
        |pin.pinnedNiveauOneCarry ∅ hEmpty (periodicIndex hf (j - 1))| ≤ 2 := by
      rcases pin.pinnedNiveauOneCarry_bound_or_exception hp3 ∅ hEmpty with
        hBound | hExceptional
      · exact hBound (periodicIndex hf (j - 1))
      · exact False.elim (hNotExceptional hExceptional)
    have hBaseNotNegTwo :
        pin.pinnedNiveauOneCarry ∅ hEmpty
            (periodicIndex hf (j - 1)) ≠ -2 := by
      have hForbidden := (pin.emptyCarry_forbidden_patterns hp3 hEmpty).2.2
        (periodicIndex hf (j - 1))
      intro hNegTwo
      have hPeriodicPred : periodicIndex hf (j - 1) + 1 =
          periodicIndex hf j := by
        rw [periodicIndex_sub_one hf]
        ring
      have hNextPositive : 0 < pin.pinnedNiveauOneCarry ∅ hEmpty
          (periodicIndex hf (j - 1) + 1) := by
        rw [hPeriodicPred]
        have hAt : pin.pinnedNiveauOneCarry ∅ hEmpty
            (periodicIndex hf j) = 1 := by
          simpa using hBaseOne 0 (by omega)
        omega
      exact hForbidden hNegTwo hNextPositive
    have hBaseCases :
        pin.pinnedNiveauOneCarry ∅ hEmpty (periodicIndex hf (j - 1)) = -1 ∨
          pin.pinnedNiveauOneCarry ∅ hEmpty (periodicIndex hf (j - 1)) = 0 := by
      have hRange := abs_le.mp hBaseBound
      omega
    rcases hBaseCases with hBaseNegative | hBaseZero
    · rcases pin.niveauTwo_paStartNegativePredecessor hp3 hNotExceptional
          hEmpty J hComplementary hJ j hj hBaseNegative
          (by simpa using hBaseOne 0 (by omega)) hCarryAt hu with
        ⟨huEq, hjTarget, huTarget⟩
      let K : Set (ZMod (2 * f)) :=
        pin.niveauTwoTarget J hComplementary hJ
      let hK : ∀ i, i ∈ K ↔ i + f ∉ K :=
        pin.niveauTwoTarget_complementary J hComplementary hJ
      have hPair : profileCharacterPair hp hf chars sigma
            (.niveauTwo J hComplementary) =
          profileCharacterPair hp hf chars sigma' (.niveauTwo K hK) := by
        rw [← pin.niveauTwoTarget_spec J hComplementary hJ]
        exact pin.target_pair_eq (.niveauTwo J hComplementary) hJ
      have hCongr := niveauTwoProfileSum_congr_left_of_pair_eq hp hf chars
        sigma sigma' J K hComplementary hK hPair
      have hTargetToggle :=
        niveauTwoProfileSum_periodicSingletonToggle_of_mem hf sigma' K hK j
          hjTarget
      rw [huTarget] at hTargetToggle
      norm_num only [Nat.cast_one, one_mul] at hTargetToggle
      have hRecurrence :
          (p : ZMod (p ^ (2 * f) - 1)) *
              niveauTwoFundamentalExponent p f hf (j + 1 + f) =
            niveauTwoFundamentalExponent p f hf (j + f) := by
        have hrec := inversePower_succ p (2 * f) (by omega : 1 ≤ p)
          (by omega) (j + f)
        rw [show j + f + 1 = j + 1 + f by ring] at hrec
        simpa only [niveauTwoFundamentalExponent] using hrec
      have hMu := niveauTwoProfileSum_mu_of_mem_not_mem
        (p := p) (f := f) (by omega) hf sigma j valid J hComplementary hj hj1
      refine ⟨Profile.periodicSymmDiff hf (Profile.niveauTwo K hK)
        {periodicIndex hf j}, ?_⟩
      simp only [profileLeftExponent, Profile.periodicSymmDiff,
        CharacterExponent.niveauTwo.injEq]
      change liftQPlusOne p f sigma.t +
          niveauTwoProfileSum hf (sigma.mu hf (periodicIndex hf j) valid) J =
        liftQPlusOne p f sigma'.t + niveauTwoProfileSum hf sigma'
          (symmDiff K (periodicIndexSet hf {periodicIndex hf j}))
      rw [hMu, hTargetToggle, hRecurrence]
      linear_combination hCongr
    · have hMinusComplementary : ∀ i,
          i ∈ symmDiff J (periodicIndexSet hf {periodicIndex hf j}) ↔
            i + f ∉ symmDiff J
              (periodicIndexSet hf {periodicIndex hf j}) := by
        intro i
        simp only [Set.mem_symmDiff, periodicIndexSet, Set.mem_setOf_eq,
          periodicIndex_add_half]
        have hi := hComplementary i
        tauto
      let JMinus : Set (ZMod (2 * f)) :=
        symmDiff J (periodicIndexSet hf {periodicIndex hf j})
      have hJMinus : Profile.niveauTwo JMinus hMinusComplementary ∈
          compatibleProfiles hp hf chars sigma sigma' := hCompatible _
      have hTargetOmit := pin.niveauTwo_paModifiedProfileTargetOmission hp3
        hpOdd hNotExceptional hEmpty J hComplementary hJ j hj hBaseZero
        (by simpa using hBaseOne 0 (by omega)) hCarryAt hu
        hMinusComplementary hJMinus
      rcases pin.niveauTwo_paStartZeroPredecessor hp3 hNotExceptional hEmpty
          J hComplementary hJ j hj hBaseZero
          (by simpa using hBaseOne 0 (by omega)) hCarryAt hu with
        ⟨huEq, _hjTarget, huTarget⟩
      refine ⟨((Profile.niveauTwo
        (pin.niveauTwoTarget JMinus hMinusComplementary hJMinus)
        (pin.niveauTwoTarget_complementary JMinus hMinusComplementary
          hJMinus)).periodicSymmDiff hf {periodicIndex hf j}), ?_⟩
      exact pin.niveauTwo_paModifiedProfileExponentIdentity j valid J
        hComplementary hj hj1 hMinusComplementary hJMinus hTargetOmit huEq
        huTarget
  · let K : Set (ZMod (2 * f)) :=
      pin.niveauTwoTarget J hComplementary hJ
    let hK : ∀ i, i ∈ K ↔ i + f ∉ K :=
      pin.niveauTwoTarget_complementary J hComplementary hJ
    let T : Set (ZMod (2 * f)) := ↑(paCyclicInterval j length)
    have hSubsetT : T ⊆ K := by
      intro i hi
      have hi' : i ∈ paCyclicInterval j length := hi
      rcases Finset.mem_image.mp hi' with ⟨k, hk, rfl⟩
      exact hNegative.2.1 (k + 1) (by omega)
        (by have := Finset.mem_range.mp hk; omega)
    have hPair : profileCharacterPair hp hf chars sigma
          (.niveauTwo J hComplementary) =
        profileCharacterPair hp hf chars sigma' (.niveauTwo K hK) := by
      rw [← pin.niveauTwoTarget_spec J hComplementary hJ]
      exact pin.target_pair_eq (.niveauTwo J hComplementary) hJ
    have hCongr := niveauTwoProfileSum_congr_left_of_pair_eq hp hf chars
      sigma sigma' J K hComplementary hK hPair
    have hToggle :=
      niveauTwoProfileSum_periodicSymmDiff_paCyclicInterval_of_subset
        (p := p) (f := f) (length := length) (by omega) hf sigma' j K hK
        hLength hInterior hEndpoint hSubsetT
    have hRecurrence :
        (p : ZMod (p ^ (2 * f) - 1)) *
            niveauTwoFundamentalExponent p f hf (j + 1 + f) =
          niveauTwoFundamentalExponent p f hf (j + f) := by
      have hrec := inversePower_succ p (2 * f) (by omega : 1 ≤ p)
        (by omega) (j + f)
      rw [show j + f + 1 = j + 1 + f by ring] at hrec
      simpa only [niveauTwoFundamentalExponent] using hrec
    have hTwiceHalf : j + (f : ZMod (2 * f)) + (f : Nat) = j := by
      calc
        j + (f : ZMod (2 * f)) + (f : Nat) = j + (2 * f : Nat) := by
          push_cast
          ring
        _ = j := by simp
    have hHalfExponent :
        niveauTwoFundamentalExponent p f hf (j + (f : ZMod (2 * f))) =
          (p : ZMod (p ^ (2 * f) - 1)) ^ f *
            niveauTwoFundamentalExponent p f hf j := by
      have hrec := niveauTwoFundamentalExponent_add_nat p f (by omega) hf
        (j + (f : ZMod (2 * f))) f
      rw [hTwiceHalf] at hrec
      exact hrec.symm
    have hMu := niveauTwoProfileSum_mu_of_mem_not_mem
      (p := p) (f := f) (by omega) hf sigma j valid J hComplementary hj hj1
    refine ⟨Profile.periodicSymmDiff hf (Profile.niveauTwo K hK)
      (↑(paCyclicInterval (periodicIndex hf j) length) : Set (ZMod f)), ?_⟩
    simp only [profileLeftExponent, Profile.periodicSymmDiff,
      CharacterExponent.niveauTwo.injEq]
    change liftQPlusOne p f sigma.t +
        niveauTwoProfileSum hf (sigma.mu hf (periodicIndex hf j) valid) J =
      liftQPlusOne p f sigma'.t + niveauTwoProfileSum hf sigma'
        (symmDiff K (periodicIndexSet hf
          (↑(paCyclicInterval (periodicIndex hf j) length) : Set (ZMod f))))
    rw [hMu, hToggle, hRecurrence, hHalfExponent]
    linear_combination hCongr

/-- The two hard-profile witnesses, the unchanged operation-profile rows, and
the common-determinant complement criterion assemble to the full `mu_j`
semisimple-support containment for a normalized positive carry string. -/
theorem pa_mu_support_subset_of_unitCarryString
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hpOdd : Odd p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (j : ZMod f) (length : Nat)
    (hBasePrev : pin.pinnedNiveauOneCarry ∅
      (niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
        hsubset ∅) (j - 1) ≤ 0)
    (hBaseOne : ∀ k, k ≤ length →
      pin.pinnedNiveauOneCarry ∅
        (niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
          hsubset ∅) (j + (k : ZMod f)) = 1)
    (hBaseEnd : pin.pinnedNiveauOneCarry ∅
      (niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
        hsubset ∅) (j + (length + 1 : Nat)) = 0)
    (hSourceZero : ∀ k, 1 ≤ k → k ≤ length + 1 →
      sigma.u (j + (k : ZMod f)) = 0)
    (hu : 1 < sigma.u j) :
    semisimpleCharacterSet hp hf chars
        (sigma.mu hf j ⟨by omega, by
          simpa using hSourceZero 1 (by omega) (by omega)⟩) ⊆
      semisimpleCharacterSet hp hf chars sigma' := by
  classical
  let hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma' :=
    niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
      hsubset ∅
  let valid : sigma.MuValid j :=
    ⟨by omega, by simpa using hSourceZero 1 (by omega) (by omega)⟩
  have hZeroSucc : sigma.u (j + 1) = 0 :=
    by simpa using hSourceZero 1 (by omega) (by omega)
  have hNoncritical : sigma' ≠ PhantomWeight.critical p f sigma'.t :=
    pin.zero_source_and_zero_emptyCarry_target_not_critical hp3 hsubset hEmpty
      (j + 1) (j + (length + 1 : Nat)) hZeroSucc hBaseEnd sigma'.t
  have hOriginalLeft : leftExponentSet hf sigma ⊆
      leftExponentSet hf sigma' :=
    leftExponentSet_subset_of_semisimpleCharacterSet_subset_of_ne_critical
      hp3 hf chars sigma sigma' hsubset hNoncritical
  have hDetOriginal : determinantExponent hf sigma =
      determinantExponent hf sigma' :=
    determinantExponent_eq_of_semisimpleCharacterSet_subset hp hf chars
      sigma sigma' hsubset
  have hDetMu : determinantExponent hf (sigma.mu hf j valid) =
      determinantExponent hf sigma' :=
    (determinantExponent_mu (by omega) hf sigma j valid).trans hDetOriginal
  apply semisimpleCharacterSet_subset_of_determinant_eq_of_left_subset hp hf
    chars (sigma.mu hf j valid) sigma' hDetMu
  apply (leftExponentSet_subset_iff_complementary_choice_of_determinant_eq
    hp hf (sigma.mu hf j valid) sigma' hDetMu).2
  intro profile
  cases profile with
  | niveauOne J =>
      by_cases hj : j ∈ J
      · by_cases hj1 : j + 1 ∈ J
        · left
          rw [profileLeftExponent_mu_niveauOne (by omega) hf sigma j valid J
            hj hj1]
          exact hOriginalLeft ⟨.niveauOne J, rfl⟩
        · obtain ⟨K, hK⟩ := pin.niveauOne_paHardProfileExponentWitness hp3
            hpOdd hsubset j length hBasePrev hBaseOne hBaseEnd hSourceZero hu
            J hj hj1
          exact Or.inl ⟨K, hK.symm⟩
      · by_cases hj1 : j + 1 ∈ J
        · have hjCompl : j ∈ Jᶜ := by simpa
          have hj1Compl : j + 1 ∉ Jᶜ := by simpa
          obtain ⟨K, hK⟩ := pin.niveauOne_paHardProfileExponentWitness hp3
            hpOdd hsubset j length hBasePrev hBaseOne hBaseEnd hSourceZero hu
            Jᶜ hjCompl hj1Compl
          exact Or.inr ⟨K, by
            simpa only [Profile.compl] using hK.symm⟩
        · right
          have hjCompl : j ∈ Jᶜ := by simpa
          have hj1Compl : j + 1 ∈ Jᶜ := by simpa
          rw [show (Profile.niveauOne J).compl = .niveauOne Jᶜ by rfl,
            profileLeftExponent_mu_niveauOne (by omega) hf sigma j valid Jᶜ
              hjCompl hj1Compl]
          exact hOriginalLeft ⟨.niveauOne Jᶜ, rfl⟩
  | niveauTwo J hJ =>
      let a0 : ZMod (2 * f) := shiftedFirstLift hf 0 j
      have ha0Index : periodicIndex hf a0 = j :=
        periodicIndex_shiftedFirstLift hf 0 j
      let a : ZMod (2 * f) := if a0 ∈ J then a0 else a0 + f
      have haIndex : periodicIndex hf a = j := by
        dsimp only [a]
        split_ifs with ha0
        · exact ha0Index
        · rw [periodicIndex_add_half, ha0Index]
      have ha : a ∈ J := by
        dsimp only [a]
        split_ifs with ha0
        · exact ha0
        · by_contra ha0f
          exact ha0 ((hJ a0).mpr ha0f)
      have hBasePrevA : pin.pinnedNiveauOneCarry ∅ hEmpty
          (periodicIndex hf (a - 1)) ≤ 0 := by
        rw [periodicIndex_sub_one hf, haIndex]
        exact hBasePrev
      have hBaseOneA : ∀ k, k ≤ length →
          pin.pinnedNiveauOneCarry ∅ hEmpty
            (periodicIndex hf (a + (k : ZMod (2 * f)))) = 1 := by
        intro k hk
        have hIndex : periodicIndex hf (a + (k : ZMod (2 * f))) =
            j + (k : ZMod f) := by
          rw [periodicIndex_eq_castHom, map_add, map_natCast,
            ← periodicIndex_eq_castHom hf a, haIndex]
        rw [hIndex]
        exact hBaseOne k hk
      have hBaseEndA : pin.pinnedNiveauOneCarry ∅ hEmpty
          (periodicIndex hf (a + (length + 1 : Nat))) = 0 := by
        have hIndex : periodicIndex hf (a + (length + 1 : Nat)) =
            j + (length + 1 : Nat) := by
          rw [periodicIndex_eq_castHom, map_add, map_natCast,
            ← periodicIndex_eq_castHom hf a, haIndex]
        rw [hIndex]
        exact hBaseEnd
      have hSourceZeroA : ∀ k, 1 ≤ k → k ≤ length + 1 →
          sigma.periodicU hf (a + (k : ZMod (2 * f))) = 0 := by
        intro k hkPositive hkEnd
        have hIndex : periodicIndex hf (a + (k : ZMod (2 * f))) =
            j + (k : ZMod f) := by
          rw [periodicIndex_eq_castHom, map_add, map_natCast,
            ← periodicIndex_eq_castHom hf a, haIndex]
        simpa only [PhantomWeight.periodicU, hIndex] using
          hSourceZero k hkPositive hkEnd
      have huA : 1 < sigma.periodicU hf a := by
        simpa only [PhantomWeight.periodicU, haIndex] using hu
      by_cases ha1 : a + 1 ∈ J
      · left
        have hEq := profileLeftExponent_mu_niveauTwo (by omega) hf sigma a
          (by simpa only [haIndex] using valid) J hJ ha ha1
        have hEq' : profileLeftExponent hf (sigma.mu hf j valid)
              (.niveauTwo J hJ) =
            profileLeftExponent hf sigma (.niveauTwo J hJ) := by
          simpa only [haIndex] using hEq
        rw [hEq']
        exact hOriginalLeft ⟨.niveauTwo J hJ, rfl⟩
      · obtain ⟨K, hK⟩ := pin.niveauTwo_paHardProfileExponentWitness hp3
          hpOdd hsubset a length hBasePrevA hBaseOneA hBaseEndA hSourceZeroA
          huA J hJ ha ha1
        left
        have hK' : profileLeftExponent hf (sigma.mu hf j valid)
              (.niveauTwo J hJ) = profileLeftExponent hf sigma' K := by
          simpa only [haIndex] using hK
        exact ⟨K, hK'.symm⟩

/-- A positive empty-profile carry string ending in zero and followed by the
specified zero source coordinates gives the `mu_j` containment of case (P.a).
The forbidden value `2` and the sharp nonexceptional carry bound normalize the
positive string to the unit string used by the assembled exponent proof. -/
-- KLSposet.Pinning.pa_mu_support_subset formalizes \label{prop:Pa} in poset.tex.
theorem pa_mu_support_subset
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hpOdd : Odd p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (j : ZMod f) (length : Nat)
    (hBasePrev : pin.pinnedNiveauOneCarry ∅
      (niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
        hsubset ∅) (j - 1) ≤ 0)
    (hBasePositive : ∀ k, k ≤ length →
      0 < pin.pinnedNiveauOneCarry ∅
        (niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
          hsubset ∅) (j + (k : ZMod f)))
    (hBaseEnd : pin.pinnedNiveauOneCarry ∅
      (niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
        hsubset ∅) (j + (length + 1 : Nat)) = 0)
    (hSourceZero : ∀ k, 1 ≤ k → k ≤ length + 1 →
      sigma.u (j + (k : ZMod f)) = 0)
    (hu : 1 < sigma.u j) :
    semisimpleCharacterSet hp hf chars
        (sigma.mu hf j ⟨by omega, by
          simpa using hSourceZero 1 (by omega) (by omega)⟩) ⊆
      semisimpleCharacterSet hp hf chars sigma' := by
  let hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma' :=
    niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
      hsubset ∅
  have hNotExceptional : ¬ ExceptionalCarryPair sigma sigma' := by
    intro hExceptional
    rcases hExceptional with ⟨rfl, huAll, huAll', ht⟩
    exact (exceptionalSemisimpleCharacterSets_incomparable hf chars sigma
      sigma' huAll huAll' ht).1 hsubset
  have hBound : ∀ i, |pin.pinnedNiveauOneCarry ∅ hEmpty i| ≤ 2 := by
    rcases pin.pinnedNiveauOneCarry_bound_or_exception hp3 ∅ hEmpty with
      hBound | hExceptional
    · exact hBound
    · exact False.elim (hNotExceptional hExceptional)
  have hNoTwo : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i ≠ 2 :=
    (pin.emptyCarry_forbidden_patterns hp3 hEmpty).1
  have hBaseOne : ∀ k, k ≤ length →
      pin.pinnedNiveauOneCarry ∅ hEmpty (j + (k : ZMod f)) = 1 := by
    intro k hk
    have hPositive := hBasePositive k hk
    have hRange := abs_le.mp (hBound (j + (k : ZMod f)))
    have hNeTwo := hNoTwo (j + (k : ZMod f))
    omega
  exact pin.pa_mu_support_subset_of_unitCarryString hp3 hpOdd hsubset j length
    hBasePrev hBaseOne hBaseEnd hSourceZero hu

/-- Under a minimal pinning, the positive-boundary case with positive source
coordinate supplies the finite positive carry string and the strict inequality
`u_j > 1`; hence the preceding case-(P.a) containment applies. -/
-- KLSposet.Pinning.pa_mu_support_subset_of_minimalPositiveBoundary formalizes \label{prop:Pa} in poset.tex.
theorem pa_mu_support_subset_of_minimalPositiveBoundary
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hpOdd : Odd p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hMinimal : pin.IsMinimal hEmpty) (hNe : sigma ≠ sigma')
    (j : ZMod f)
    (hPrev : pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) ≤ 0)
    (hCurrent : 0 < pin.pinnedNiveauOneCarry ∅ hEmpty j)
    (huPositive : 0 < sigma.u j) :
    semisimpleCharacterSet hp hf chars
        (sigma.mu hf j ⟨huPositive, by
          rcases (pin.preliminaries hp3 hsubset hEmpty hMinimal hNe).2.1 j
              hPrev hCurrent with ⟨length, _, _, hZero⟩
          simpa using hZero 1 (by omega) (by omega)⟩) ⊆
      semisimpleCharacterSet hp hf chars sigma' := by
  rcases (pin.preliminaries hp3 hsubset hEmpty hMinimal hNe).2.1 j hPrev
      hCurrent with ⟨length, hPositive, hEnd, hZero⟩
  have hValidNoninvertible := pin.positiveBoundaryPositive_mu_validNoninvertible
    hEmpty hMinimal j huPositive
      (by simpa using hZero 1 (by omega) (by omega)) hCurrent
  have hu : 1 < sigma.u j := by
    have hNotOne : sigma.u j ≠ 1 := by
      intro hOne
      exact hValidNoninvertible.2 ⟨hOne,
        by simpa using hZero 1 (by omega) (by omega)⟩
    omega
  exact pin.pa_mu_support_subset hp3 hpOdd hsubset j length hPrev hPositive
    hEnd hZero hu

/-- At the beginning of the positive empty-profile carry string in case
(P.b), a vanishing source coordinate and a nonpositive predecessor force the
predecessor to vanish; the target selects the start with coordinate one. -/
theorem niveauOne_pbBaseStartTargetCoordinate
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (j : ZMod f) (hu : sigma.u j = 0)
    (hPrev : pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) ≤ 0)
    (hAt : pin.pinnedNiveauOneCarry ∅ hEmpty j = 1) :
    pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) = 0 ∧
      j ∈ pin.niveauOneTarget ∅ hEmpty ∧ sigma'.u j = 1 := by
  have hEquation := pin.niveauOne_paCarryEquation ∅ hEmpty j hu
  rw [hAt] at hEquation
  have huUpper : (sigma'.u j : Int) ≤ p := by
    exact_mod_cast sigma'.u_le j
  by_cases hj : j ∈ pin.niveauOneTarget ∅ hEmpty
  · simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hj]
      at hEquation
    have hPrevNonnegative :
        0 ≤ pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) := by
      nlinarith
    have hPrevZero : pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) = 0 :=
      le_antisymm hPrev hPrevNonnegative
    rw [hPrevZero] at hEquation
    exact ⟨hPrevZero, hj, by omega⟩
  · simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hj]
      at hEquation
    have hProductNonpositive :
        (p : Int) * pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) hPrev
    omega

/-- At the first zero empty-profile carry after the case-(P.b) string, the
target omits the endpoint and has coordinate `p` there. -/
theorem niveauOne_pbBaseEndpointTargetCoordinate
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod f) (hu : sigma.u i = 0)
    (hPrev : pin.pinnedNiveauOneCarry ∅ hEmpty (i - 1) = 1)
    (hAt : pin.pinnedNiveauOneCarry ∅ hEmpty i = 0) :
    i ∉ pin.niveauOneTarget ∅ hEmpty ∧ sigma'.u i = p := by
  have hTarget := pin.niveauOne_paEndpointTargetCoordinate ∅ hEmpty i hu hPrev hAt
  by_cases hi : i ∈ pin.niveauOneTarget ∅ hEmpty
  · exfalso
    have hSign := hTarget.1
    simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hi]
      at hSign
  · exact ⟨hi, hTarget.2⟩

/-- At the start of case (P.b), any compatible niveau-one profile selecting
the start has zero predecessor carry and current carry `-1` or `1`. -/
theorem niveauOne_pbStartCarryDichotomy
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈ compatibleProfiles hp hf chars sigma sigma')
    (j : ZMod f) (hj : j ∈ J) (hu : sigma.u j = 0)
    (hBasePrev : pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) = 0)
    (hBaseAt : pin.pinnedNiveauOneCarry ∅ hEmpty j = 1) :
    pin.pinnedNiveauOneCarry J hJ (j - 1) = 0 ∧
      (pin.pinnedNiveauOneCarry J hJ j = -1 ∨
        pin.pinnedNiveauOneCarry J hJ j = 1) := by
  rcases pin.pairedCarry_bounds_or_exception hp3 hEmpty (.niveauOne J) hJ with
    hBounds | hExceptional
  · rcases (pin.niveauOnePairedCarryAlternative_normalized hEmpty J hJ j).1 hj
        with hSum | hDifference
    · rcases boundedHomogeneousPair_eq_zero hp3
          (hBounds.1 (j - 1)) (hBounds.1 j) hSum with ⟨hSumPrev, hSumAt⟩
      have hPrevDouble :=
        pin.two_mul_pairedCarrySum hEmpty (.niveauOne J) hJ (j - 1)
      have hAtDouble := pin.two_mul_pairedCarrySum hEmpty (.niveauOne J) hJ j
      simp only [sameNiveauCarry, baseCarryAt, hSumPrev, hSumAt,
        hBasePrev, hBaseAt] at hPrevDouble hAtDouble
      exact ⟨by omega, Or.inl (by omega)⟩
    · have hRecurrence :
          (p : Int) * pin.pairedCarryDifference hEmpty (.niveauOne J) hJ
              (j - 1) =
            pin.pairedCarryDifference hEmpty (.niveauOne J) hJ j := by
        rw [hu] at hDifference
        norm_num at hDifference
        omega
      rcases boundedHomogeneousPair_eq_zero hp3
          (hBounds.2 (j - 1)) (hBounds.2 j) hRecurrence with
        ⟨hDifferencePrev, hDifferenceAt⟩
      have hPrevDouble :=
        pin.two_mul_pairedCarryDifference hEmpty (.niveauOne J) hJ (j - 1)
      have hAtDouble :=
        pin.two_mul_pairedCarryDifference hEmpty (.niveauOne J) hJ j
      simp only [sameNiveauCarry, baseCarryAt, hDifferencePrev, hDifferenceAt,
        hBasePrev, hBaseAt] at hPrevDouble hAtDouble
      exact ⟨by omega, Or.inr (by omega)⟩
  · exact False.elim (hNotExceptional hExceptional)

/-- The doubled-index version of the case-(P.b) start carry dichotomy. -/
theorem niveauTwo_pbStartCarryDichotomy
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (a : ZMod (2 * f)) (ha : a ∈ J)
    (hu : sigma.periodicU hf a = 0)
    (hBasePrev : pin.pinnedNiveauOneCarry ∅ hEmpty
      (periodicIndex hf (a - 1)) = 0)
    (hBaseAt : pin.pinnedNiveauOneCarry ∅ hEmpty
      (periodicIndex hf a) = 1) :
    pin.pinnedNiveauTwoCarry J hComplementary hJ (a - 1) = 0 ∧
      (pin.pinnedNiveauTwoCarry J hComplementary hJ a = -1 ∨
        pin.pinnedNiveauTwoCarry J hComplementary hJ a = 1) := by
  rcases pin.pairedCarry_bounds_or_exception hp3 hEmpty
      (.niveauTwo J hComplementary) hJ with hBounds | hExceptional
  · rcases (pin.niveauTwoPairedCarryAlternative_normalized
        hEmpty J hComplementary hJ a).1 ha with hSum | hDifference
    · rcases boundedHomogeneousPair_eq_zero hp3
          (hBounds.1 (a - 1)) (hBounds.1 a) hSum with ⟨hSumPrev, hSumAt⟩
      have hPrevDouble := pin.two_mul_pairedCarrySum hEmpty
        (.niveauTwo J hComplementary) hJ (a - 1)
      have hAtDouble := pin.two_mul_pairedCarrySum hEmpty
        (.niveauTwo J hComplementary) hJ a
      simp only [sameNiveauCarry, baseCarryAt, hSumPrev, hSumAt,
        hBasePrev, hBaseAt] at hPrevDouble hAtDouble
      exact ⟨by omega, Or.inl (by omega)⟩
    · have hRecurrence :
          (p : Int) * pin.pairedCarryDifference hEmpty
              (.niveauTwo J hComplementary) hJ (a - 1) =
            pin.pairedCarryDifference hEmpty
              (.niveauTwo J hComplementary) hJ a := by
        rw [hu] at hDifference
        norm_num at hDifference
        omega
      rcases boundedHomogeneousPair_eq_zero hp3
          (hBounds.2 (a - 1)) (hBounds.2 a) hRecurrence with
        ⟨hDifferencePrev, hDifferenceAt⟩
      have hPrevDouble := pin.two_mul_pairedCarryDifference hEmpty
        (.niveauTwo J hComplementary) hJ (a - 1)
      have hAtDouble := pin.two_mul_pairedCarryDifference hEmpty
        (.niveauTwo J hComplementary) hJ a
      simp only [sameNiveauCarry, baseCarryAt, hDifferencePrev, hDifferenceAt,
        hBasePrev, hBaseAt] at hPrevDouble hAtDouble
      exact ⟨by omega, Or.inr (by omega)⟩
  · exact False.elim (hNotExceptional hExceptional)

/-- At the terminal target coordinate `p` in case (P.b), every compatible
niveau-one profile has zero current carry. -/
theorem niveauOne_pbEndpointCarryZero
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈ compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod f) (hu : sigma.u i = 0) (hu' : sigma'.u i = p)
    (hBasePrev : pin.pinnedNiveauOneCarry ∅ hEmpty (i - 1) = 1)
    (hBaseAt : pin.pinnedNiveauOneCarry ∅ hEmpty i = 0) :
    pin.pinnedNiveauOneCarry J hJ i = 0 := by
  have hBound : ∀ k, |pin.pinnedNiveauOneCarry J hJ k| ≤ 2 :=
    (pin.pinnedNiveauOneCarry_bound_or_exception hp3 J hJ).resolve_right
      hNotExceptional
  have hEpsilon :
      (Profile.niveauOne (pin.niveauOneTarget J hJ)).sign i = 1 ∨
        (Profile.niveauOne (pin.niveauOneTarget J hJ)).sign i = -1 := by
    by_cases hi : i ∈ pin.niveauOneTarget J hJ
    · right
      simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hi]
    · left
      simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hi]
  have hPrevOdd : Odd (pin.pinnedNiveauOneCarry J hJ (i - 1)) := by
    have hParity := pin.pairedCarry_difference_even hEmpty (.niveauOne J) hJ
      (i - 1)
    simp only [sameNiveauCarry, baseCarryAt, hBasePrev] at hParity
    rcases hParity with ⟨r, hr⟩
    exact ⟨r, by omega⟩
  have hAtEven : Even (pin.pinnedNiveauOneCarry J hJ i) := by
    have hParity := pin.pairedCarry_difference_even hEmpty (.niveauOne J) hJ i
    simp only [sameNiveauCarry, baseCarryAt, hBaseAt, sub_zero] at hParity
    exact hParity
  have hEquation := pin.niveauOne_paCarryEquation J hJ i hu
  rw [hu'] at hEquation
  rcases paEndpointCarryStep hp3 hEpsilon (hBound (i - 1)) (hBound i)
      hPrevOdd hAtEven hEquation with hPositive | hNegative
  · exact hPositive.2.1
  · exact hNegative.2.1

/-- The doubled-index version of the case-(P.b) terminal carry calculation. -/
theorem niveauTwo_pbEndpointCarryZero
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ k, k ∈ J ↔ k + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod (2 * f))
    (hu : sigma.periodicU hf i = 0)
    (hu' : sigma'.periodicU hf i = p)
    (hBasePrev : pin.pinnedNiveauOneCarry ∅ hEmpty
      (periodicIndex hf (i - 1)) = 1)
    (hBaseAt : pin.pinnedNiveauOneCarry ∅ hEmpty
      (periodicIndex hf i) = 0) :
    pin.pinnedNiveauTwoCarry J hComplementary hJ i = 0 := by
  have hBound : ∀ k, |pin.pinnedNiveauTwoCarry J hComplementary hJ k| ≤ 2 :=
    pin.pinnedNiveauTwoCarry_abs_le_two hp3 J hComplementary hJ
  have hEpsilon :
      (Profile.niveauTwo (pin.niveauTwoTarget J hComplementary hJ)
        (pin.niveauTwoTarget_complementary J hComplementary hJ)).sign i = 1 ∨
      (Profile.niveauTwo (pin.niveauTwoTarget J hComplementary hJ)
        (pin.niveauTwoTarget_complementary J hComplementary hJ)).sign i = -1 := by
    by_cases hi : i ∈ pin.niveauTwoTarget J hComplementary hJ
    · right
      simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hi]
    · left
      simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hi]
  have hPrevOdd :
      Odd (pin.pinnedNiveauTwoCarry J hComplementary hJ (i - 1)) := by
    have hParity := pin.pairedCarry_difference_even hEmpty
      (.niveauTwo J hComplementary) hJ (i - 1)
    simp only [sameNiveauCarry, baseCarryAt, hBasePrev] at hParity
    rcases hParity with ⟨r, hr⟩
    exact ⟨r, by omega⟩
  have hAtEven : Even (pin.pinnedNiveauTwoCarry J hComplementary hJ i) := by
    have hParity := pin.pairedCarry_difference_even hEmpty
      (.niveauTwo J hComplementary) hJ i
    simp only [sameNiveauCarry, baseCarryAt, hBaseAt, sub_zero] at hParity
    exact hParity
  have hEquation := pin.niveauTwo_paCarryEquation J hComplementary hJ i hu
  rw [hu'] at hEquation
  rcases paEndpointCarryStep hp3 hEpsilon (hBound (i - 1)) (hBound i)
      hPrevOdd hAtEven hEquation with hPositive | hNegative
  · exact hPositive.2.1
  · exact hNegative.2.1

/-- Once the case-(P.b) start and endpoint carries have been identified, a
niveau-one profile selecting both modified coordinates admits the required
target profile.  A positive start toggles the whole carry interval, while a
negative start toggles only the initial coordinate. -/
theorem niveauOne_pbProfileExponentWitness_of_carries
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈
      compatibleProfiles hp hf chars sigma sigma')
    (j : ZMod f) (valid : sigma.ThetaValid j)
    (hj : j ∈ J) (hj1 : j + 1 ∈ J)
    (hLength : length + 1 < f)
    (hSourceZero : ∀ k, k ≤ length →
      sigma.u (j + (k + 1 : Nat)) = 0)
    (huStart : sigma.u j = 0) (huTargetStart : sigma'.u j = 1)
    (hStartPrev : pin.pinnedNiveauOneCarry J hJ (j - 1) = 0)
    (hStart : pin.pinnedNiveauOneCarry J hJ j = -1 ∨
      pin.pinnedNiveauOneCarry J hJ j = 1)
    (hEnd : pin.pinnedNiveauOneCarry J hJ
      (j + (length + 1 : Nat)) = 0) :
    ∃ K : Set (ZMod f),
      profileLeftExponent hf (sigma.theta hf j valid) (.niveauOne J) =
        profileLeftExponent hf sigma' (.niveauOne K) := by
  classical
  let K : Set (ZMod f) := pin.niveauOneTarget J hJ
  have hPair : profileCharacterPair hp hf chars sigma (.niveauOne J) =
      profileCharacterPair hp hf chars sigma' (.niveauOne K) := by
    rw [← pin.niveauOneTarget_spec J hJ]
    exact pin.target_pair_eq (.niveauOne J) hJ
  have hCongr := niveauOneProfileSum_congr_left_of_pair_eq hp hf chars
    sigma sigma' J K hPair
  have hTheta := profileLeftExponent_theta_niveauOne_of_mem_mem
    (by omega : 1 ≤ p) hf sigma j valid J hj hj1
  rcases hStart with hNegative | hPositive
  · have hEquation := pin.niveauOne_paCarryEquation J hJ j huStart
    have hjTarget : j ∉ K := by
      intro hjK
      have hSign : (Profile.niveauOne K).sign j = -1 := by
        simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set,
          hjK]
      rw [hSign, huTargetStart, hStartPrev, hNegative] at hEquation
      norm_num at hEquation
    have hToggle := niveauOne_pbSingletonToggle hf sigma' K j hjTarget
      huTargetStart
    refine ⟨symmDiff K {j}, ?_⟩
    rw [hTheta]
    simp only [profileLeftExponent, CharacterExponent.niveauOne.injEq]
    rw [hToggle]
    linear_combination hCongr
  · let T : Set (ZMod f) := ↑(paCyclicInterval j length)
    have hSigned := pin.niveauOne_pbSignedIntervalWeightedSum J hJ j hLength
      hSourceZero hPositive hEnd
    have hToggle := niveauOneProfileSum_symmDiff_eq_add_signed hf sigma' K T
    have hfun :
        (fun i : ZMod f ↦
          ((Profile.niveauOne T).indicator i : Int) *
            (Profile.niveauOne K).sign i * (sigma'.u i : Int)) =
          (fun i : ZMod f ↦ T.indicator (fun _ ↦ (1 : Int)) i *
            ((Profile.niveauOne K).sign i * (sigma'.u i : Int))) := by
      funext i
      by_cases hi : i ∈ T <;>
        simp [Profile.indicator, Profile.Contains, Profile.set, Set.indicator,
          hi]
    rw [hfun, hSigned] at hToggle
    refine ⟨symmDiff K T, ?_⟩
    rw [hTheta]
    simp only [profileLeftExponent, CharacterExponent.niveauOne.injEq]
    rw [hToggle]
    linear_combination hCongr

/-- Once the case-(P.b) carries are known, every relevant complementary
niveau-two profile admits a complementary target profile with the same left
exponent after applying `theta`.  The positive branch toggles the full
periodic interval and the negative branch toggles the periodic singleton. -/
theorem niveauTwo_pbProfileExponentWitness_of_carries
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (a : ZMod (2 * f))
    (valid : sigma.ThetaValid (periodicIndex hf a))
    (ha : a ∈ J) (ha1 : a + 1 ∈ J)
    (hLength : length + 1 < f)
    (hSourceZero : ∀ k, k ≤ length →
      sigma.periodicU hf (a + (k + 1 : Nat)) = 0)
    (huStart : sigma.periodicU hf a = 0)
    (huTargetStart : sigma'.periodicU hf a = 1)
    (hStartPrev : pin.pinnedNiveauTwoCarry J hComplementary hJ (a - 1) = 0)
    (hStart : pin.pinnedNiveauTwoCarry J hComplementary hJ a = -1 ∨
      pin.pinnedNiveauTwoCarry J hComplementary hJ a = 1)
    (hEnd : pin.pinnedNiveauTwoCarry J hComplementary hJ
      (a + (length + 1 : Nat)) = 0) :
    ∃ (K : Set (ZMod (2 * f))) (hK : ∀ i, i ∈ K ↔ i + f ∉ K),
      profileLeftExponent hf
          (sigma.theta hf (periodicIndex hf a) valid)
          (.niveauTwo J hComplementary) =
        profileLeftExponent hf sigma' (.niveauTwo K hK) := by
  classical
  let K : Set (ZMod (2 * f)) := pin.niveauTwoTarget J hComplementary hJ
  let hK : ∀ i, i ∈ K ↔ i + f ∉ K :=
    pin.niveauTwoTarget_complementary J hComplementary hJ
  have hPair :
      profileCharacterPair hp hf chars sigma (.niveauTwo J hComplementary) =
        profileCharacterPair hp hf chars sigma' (.niveauTwo K hK) := by
    rw [← pin.niveauTwoTarget_spec J hComplementary hJ]
    exact pin.target_pair_eq (.niveauTwo J hComplementary) hJ
  have hCongr := niveauTwoProfileSum_congr_left_of_pair_eq hp hf chars
    sigma sigma' J K hComplementary hK hPair
  have hTheta := profileLeftExponent_theta_niveauTwo_of_mem_mem hp hf sigma a
    valid J hComplementary ha ha1
  rcases hStart with hNegative | hPositive
  · have hEquation := pin.niveauTwo_paCarryEquation J hComplementary hJ a
      huStart
    have haTarget : a ∉ K := by
      intro haK
      have hSign : (Profile.niveauTwo K hK).sign a = -1 := by
        simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set,
          haK]
      rw [hSign, huTargetStart, hStartPrev, hNegative] at hEquation
      norm_num at hEquation
    let T : Set (ZMod (2 * f)) :=
      periodicIndexSet hf {periodicIndex hf a}
    let L : Set (ZMod (2 * f)) := symmDiff K T
    have hL : ∀ i, i ∈ L ↔ i + f ∉ L := by
      intro i
      simp only [L, T, Set.mem_symmDiff, periodicIndexSet, Set.mem_setOf_eq,
        Set.mem_singleton_iff, periodicIndex_add_half]
      have hKi := hK i
      tauto
    have hToggle := niveauTwo_pbPeriodicSingletonToggle hf sigma' K hK a
      haTarget huTargetStart
    change niveauTwoProfileSum hf sigma' L = _ at hToggle
    refine ⟨L, hL, ?_⟩
    rw [hTheta]
    simp only [profileLeftExponent, CharacterExponent.niveauTwo.injEq]
    rw [hToggle]
    linear_combination hCongr
  · let T : Set (ZMod (2 * f)) := periodicIndexSet hf
        (↑(paCyclicInterval (periodicIndex hf a) length) : Set (ZMod f))
    let L : Set (ZMod (2 * f)) := symmDiff K T
    have hL : ∀ i, i ∈ L ↔ i + f ∉ L := by
      intro i
      simp only [L, T, Set.mem_symmDiff, periodicIndexSet, Set.mem_setOf_eq,
        periodicIndex_add_half]
      have hKi := hK i
      tauto
    have hSigned := pin.niveauTwo_pbSignedPeriodicIntervalWeightedSum J
      hComplementary hJ a hLength hSourceZero hPositive hEnd
    have hToggle := niveauTwoProfileSum_symmDiff_eq_add_signed hf sigma' K T hK
    rw [hSigned] at hToggle
    change niveauTwoProfileSum hf sigma' L = _ at hToggle
    refine ⟨L, hL, ?_⟩
    rw [hTheta]
    simp only [profileLeftExponent, CharacterExponent.niveauTwo.injEq]
    rw [hToggle]
    linear_combination hCongr

/-- The two case-(P.b) hard-profile witnesses, the unchanged theta rows, and
the common-determinant complement criterion imply theta support containment.
This isolates the remaining case-(P.b) work to producing the concrete carry
hypotheses for the two witnesses. -/
theorem pb_theta_support_subset_of_profileExponentWitnesses
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hNoncritical : sigma' ≠ PhantomWeight.critical p f sigma'.t)
    (j : ZMod f) (valid : sigma.ThetaValid j)
    (hNiveauOne : ∀ (J : Set (ZMod f))
      (_hJ : Profile.niveauOne J ∈
        compatibleProfiles hp hf chars sigma sigma'),
      j ∈ J → j + 1 ∈ J →
        ∃ K : Set (ZMod f),
          profileLeftExponent hf (sigma.theta hf j valid) (.niveauOne J) =
            profileLeftExponent hf sigma' (.niveauOne K))
    (hNiveauTwo : ∀ (J : Set (ZMod (2 * f)))
      (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
      (_hJ : Profile.niveauTwo J hComplementary ∈
        compatibleProfiles hp hf chars sigma sigma')
      (a : ZMod (2 * f)), periodicIndex hf a = j →
      a ∈ J → a + 1 ∈ J →
        ∃ (K : Set (ZMod (2 * f))) (hK : ∀ i, i ∈ K ↔ i + f ∉ K),
          profileLeftExponent hf (sigma.theta hf j valid)
              (.niveauTwo J hComplementary) =
            profileLeftExponent hf sigma' (.niveauTwo K hK)) :
    semisimpleCharacterSet hp hf chars (sigma.theta hf j valid) ⊆
      semisimpleCharacterSet hp hf chars sigma' := by
  classical
  have hOriginalLeft : leftExponentSet hf sigma ⊆
      leftExponentSet hf sigma' :=
    leftExponentSet_subset_of_semisimpleCharacterSet_subset_of_ne_critical
      hp3 hf chars sigma sigma' hsubset hNoncritical
  have hDetOriginal : determinantExponent hf sigma =
      determinantExponent hf sigma' :=
    determinantExponent_eq_of_semisimpleCharacterSet_subset hp hf chars
      sigma sigma' hsubset
  have hDetTheta : determinantExponent hf (sigma.theta hf j valid) =
      determinantExponent hf sigma' :=
    (determinantExponent_theta (by omega) hf sigma j valid).trans hDetOriginal
  apply semisimpleCharacterSet_subset_of_determinant_eq_of_left_subset hp hf
    chars (sigma.theta hf j valid) sigma' hDetTheta
  apply (leftExponentSet_subset_iff_complementary_choice_of_determinant_eq
    hp hf (sigma.theta hf j valid) sigma' hDetTheta).2
  intro profile
  cases profile with
  | niveauOne J =>
      by_cases hj : j ∈ J
      · by_cases hj1 : j + 1 ∈ J
        · let hJ := niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars
            sigma sigma' hsubset J
          obtain ⟨K, hK⟩ := hNiveauOne J hJ hj hj1
          exact Or.inl ⟨.niveauOne K, hK.symm⟩
        · left
          rw [profileLeftExponent_theta_niveauOne hf sigma j valid J hj hj1]
          exact hOriginalLeft ⟨.niveauOne J, rfl⟩
      · by_cases hj1 : j + 1 ∈ J
        · right
          have hjCompl : j ∈ Jᶜ := by simpa
          have hj1Compl : j + 1 ∉ Jᶜ := by simpa
          rw [show (Profile.niveauOne J).compl = .niveauOne Jᶜ by rfl,
            profileLeftExponent_theta_niveauOne hf sigma j valid Jᶜ
              hjCompl hj1Compl]
          exact hOriginalLeft ⟨.niveauOne Jᶜ, rfl⟩
        · right
          have hjCompl : j ∈ Jᶜ := by simpa
          have hj1Compl : j + 1 ∈ Jᶜ := by simpa
          let hJCompl := niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars
            sigma sigma' hsubset Jᶜ
          obtain ⟨K, hK⟩ := hNiveauOne Jᶜ hJCompl hjCompl hj1Compl
          exact ⟨.niveauOne K, by
            simpa only [Profile.compl] using hK.symm⟩
  | niveauTwo J hJ =>
      let a0 : ZMod (2 * f) := shiftedFirstLift hf 0 j
      have ha0Index : periodicIndex hf a0 = j :=
        periodicIndex_shiftedFirstLift hf 0 j
      let a : ZMod (2 * f) := if a0 ∈ J then a0 else a0 + f
      have haIndex : periodicIndex hf a = j := by
        dsimp only [a]
        split_ifs with ha0
        · exact ha0Index
        · rw [periodicIndex_add_half, ha0Index]
      have ha : a ∈ J := by
        dsimp only [a]
        split_ifs with ha0
        · exact ha0
        · by_contra ha0f
          exact ha0 ((hJ a0).mpr ha0f)
      have hCompatible : Profile.niveauTwo J hJ ∈
          compatibleProfiles hp hf chars sigma sigma' :=
        mem_compatibleProfiles_of_subset_of_ne_critical hp3 hf chars sigma
          sigma' hsubset hNoncritical (.niveauTwo J hJ)
      by_cases ha1 : a + 1 ∈ J
      · obtain ⟨K, hK, hEq⟩ := hNiveauTwo J hJ hCompatible a haIndex ha ha1
        exact Or.inl ⟨.niveauTwo K hK, hEq.symm⟩
      · left
        have hEq := profileLeftExponent_theta_niveauTwo hp hf sigma a
          (by simpa only [haIndex] using valid) J hJ ha ha1
        have hEq' : profileLeftExponent hf (sigma.theta hf j valid)
              (.niveauTwo J hJ) =
            profileLeftExponent hf sigma (.niveauTwo J hJ) := by
          simpa only [haIndex] using hEq
        rw [hEq']
        exact hOriginalLeft ⟨.niveauTwo J hJ, rfl⟩

/-- A positive empty-profile carry string starting at a zero source coordinate,
ending in zero, and followed by the specified zero source coordinates gives
the `theta_j` containment asserted in the first part of case (P.b). -/
-- KLSposet.Pinning.pb_theta_support_subset formalizes \label{prop:Pb} in poset.tex.
theorem pb_theta_support_subset
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (j : ZMod f) (length : Nat)
    (hBasePrev : pin.pinnedNiveauOneCarry ∅
      (niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
        hsubset ∅) (j - 1) ≤ 0)
    (hBasePositive : ∀ k, k ≤ length →
      0 < pin.pinnedNiveauOneCarry ∅
        (niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
          hsubset ∅) (j + (k : ZMod f)))
    (hBaseEnd : pin.pinnedNiveauOneCarry ∅
      (niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
        hsubset ∅) (j + (length + 1 : Nat)) = 0)
    (hSourceZero : ∀ k, k ≤ length + 1 →
      sigma.u (j + (k : ZMod f)) = 0) :
    semisimpleCharacterSet hp hf chars
        (sigma.theta hf j ⟨by
          have hu := hSourceZero 0 (by omega)
          simp only [Nat.cast_zero, add_zero] at hu
          omega, by
          simpa using hSourceZero 1 (by omega)⟩) ⊆
      semisimpleCharacterSet hp hf chars sigma' := by
  classical
  let hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma' :=
    niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
      hsubset ∅
  have hNotExceptional : ¬ ExceptionalCarryPair sigma sigma' := by
    intro hExceptional
    rcases hExceptional with ⟨rfl, huAll, huAll', ht⟩
    exact (exceptionalSemisimpleCharacterSets_incomparable hf chars sigma
      sigma' huAll huAll' ht).1 hsubset
  have hBound : ∀ i, |pin.pinnedNiveauOneCarry ∅ hEmpty i| ≤ 2 := by
    rcases pin.pinnedNiveauOneCarry_bound_or_exception hp3 ∅ hEmpty with
      hBound | hExceptional
    · exact hBound
    · exact False.elim (hNotExceptional hExceptional)
  have hNoTwo : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i ≠ 2 :=
    (pin.emptyCarry_forbidden_patterns hp3 hEmpty).1
  have hBaseOne : ∀ k, k ≤ length →
      pin.pinnedNiveauOneCarry ∅ hEmpty (j + (k : ZMod f)) = 1 := by
    intro k hk
    have hPositive := hBasePositive k hk
    have hRange := abs_le.mp (hBound (j + (k : ZMod f)))
    have hNeTwo := hNoTwo (j + (k : ZMod f))
    omega
  have hBaseAt : pin.pinnedNiveauOneCarry ∅ hEmpty j = 1 := by
    simpa using hBaseOne 0 (by omega)
  have huStart : sigma.u j = 0 := by
    simpa using hSourceZero 0 (by omega)
  let valid : sigma.ThetaValid j := ⟨by rw [huStart]; omega, by
    simpa using hSourceZero 1 (by omega)⟩
  have hBaseStart := pin.niveauOne_pbBaseStartTargetCoordinate hEmpty j huStart
    hBasePrev hBaseAt
  have hBasePrevZero : pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) = 0 :=
    hBaseStart.1
  have huTargetStart : sigma'.u j = 1 := hBaseStart.2.2
  have hLength : length + 1 < f :=
    paPositiveString_length_lt_period hf j
      (pin.pinnedNiveauOneCarry ∅ hEmpty) hBaseOne hBaseEnd
  have hSourceZeroSucc : ∀ k, k ≤ length →
      sigma.u (j + (k + 1 : Nat)) = 0 := by
    intro k hk
    exact hSourceZero (k + 1) (by omega)
  have hEndPred : j + (length + 1 : Nat) - 1 =
      j + (length : ZMod f) := by
    push_cast
    ring
  have hBaseEndPrev : pin.pinnedNiveauOneCarry ∅ hEmpty
      (j + (length + 1 : Nat) - 1) = 1 := by
    rw [hEndPred]
    exact hBaseOne length (by omega)
  have huEnd : sigma.u (j + (length + 1 : Nat)) = 0 :=
    hSourceZero (length + 1) (by omega)
  have hBaseEndpoint := pin.niveauOne_pbBaseEndpointTargetCoordinate hEmpty
    (j + (length + 1 : Nat)) huEnd hBaseEndPrev hBaseEnd
  have huTargetEnd : sigma'.u (j + (length + 1 : Nat)) = p :=
    hBaseEndpoint.2
  have hNoncritical : sigma' ≠ PhantomWeight.critical p f sigma'.t :=
    pin.zero_source_and_zero_emptyCarry_target_not_critical hp3 hsubset hEmpty
      (j + 1) (j + (length + 1 : Nat))
      (by simpa using hSourceZero 1 (by omega)) hBaseEnd sigma'.t
  apply pb_theta_support_subset_of_profileExponentWitnesses hp3 hsubset
    hNoncritical j valid
  · intro J hJ hj hj1
    have hStart := pin.niveauOne_pbStartCarryDichotomy hp3 hNotExceptional
      hEmpty J hJ j hj huStart hBasePrevZero hBaseAt
    have hEnd := pin.niveauOne_pbEndpointCarryZero hp3 hNotExceptional hEmpty
      J hJ (j + (length + 1 : Nat)) huEnd huTargetEnd hBaseEndPrev hBaseEnd
    exact pin.niveauOne_pbProfileExponentWitness_of_carries J hJ j valid hj hj1
      hLength hSourceZeroSucc huStart huTargetStart hStart.1 hStart.2 hEnd
  · intro J hComplementary hJ a haIndex ha ha1
    have hPeriodicIndex (k : Nat) :
        periodicIndex hf (a + (k : ZMod (2 * f))) =
          j + (k : ZMod f) := by
      rw [periodicIndex_eq_castHom, map_add, map_natCast,
        ← periodicIndex_eq_castHom hf a, haIndex]
    have hBasePrevA : pin.pinnedNiveauOneCarry ∅ hEmpty
        (periodicIndex hf (a - 1)) = 0 := by
      rw [periodicIndex_sub_one, haIndex]
      exact hBasePrevZero
    have hBaseAtA : pin.pinnedNiveauOneCarry ∅ hEmpty
        (periodicIndex hf a) = 1 := by
      rw [haIndex]
      exact hBaseAt
    have huStartA : sigma.periodicU hf a = 0 := by
      simpa only [PhantomWeight.periodicU, haIndex] using huStart
    have huTargetStartA : sigma'.periodicU hf a = 1 := by
      simpa only [PhantomWeight.periodicU, haIndex] using huTargetStart
    have hSourceZeroA : ∀ k, k ≤ length →
        sigma.periodicU hf (a + (k + 1 : Nat)) = 0 := by
      intro k hk
      simp only [PhantomWeight.periodicU, hPeriodicIndex]
      exact hSourceZero (k + 1) (by omega)
    have hStart := pin.niveauTwo_pbStartCarryDichotomy hp3 hNotExceptional
      hEmpty J hComplementary hJ a ha huStartA hBasePrevA hBaseAtA
    have hEndPredIndex :
        periodicIndex hf (a + (length + 1 : Nat) - 1) =
          j + (length : ZMod f) := by
      rw [periodicIndex_sub_one, hPeriodicIndex]
      push_cast
      ring
    have hBaseEndPrevA : pin.pinnedNiveauOneCarry ∅ hEmpty
        (periodicIndex hf (a + (length + 1 : Nat) - 1)) = 1 := by
      rw [hEndPredIndex]
      exact hBaseOne length (by omega)
    have hBaseEndA : pin.pinnedNiveauOneCarry ∅ hEmpty
        (periodicIndex hf (a + (length + 1 : Nat))) = 0 := by
      rw [hPeriodicIndex]
      exact hBaseEnd
    have huEndA : sigma.periodicU hf (a + (length + 1 : Nat)) = 0 := by
      simpa only [PhantomWeight.periodicU, hPeriodicIndex] using huEnd
    have huTargetEndA : sigma'.periodicU hf
        (a + (length + 1 : Nat)) = p := by
      simpa only [PhantomWeight.periodicU, hPeriodicIndex] using huTargetEnd
    have hEnd := pin.niveauTwo_pbEndpointCarryZero hp3 hEmpty J
      hComplementary hJ (a + (length + 1 : Nat)) huEndA huTargetEndA
      hBaseEndPrevA hBaseEndA
    have hWitness := pin.niveauTwo_pbProfileExponentWitness_of_carries J
      hComplementary hJ a (by simpa only [haIndex] using valid) ha ha1
      hLength hSourceZeroA huStartA huTargetStartA hStart.1 hStart.2 hEnd
    simpa only [haIndex] using hWitness

/-- Under a minimal pinning, a positive empty-profile boundary at a zero source
coordinate supplies the finite positive carry string and the zero-coordinate
interval required by the direct case-(P.b) containment theorem. -/
-- KLSposet.Pinning.pb_theta_support_subset_of_minimalPositiveBoundary formalizes \label{prop:Pb} in poset.tex.
theorem pb_theta_support_subset_of_minimalPositiveBoundary
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hMinimal : pin.IsMinimal hEmpty) (hNe : sigma ≠ sigma')
    (j : ZMod f)
    (hPrev : pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) ≤ 0)
    (hCurrent : 0 < pin.pinnedNiveauOneCarry ∅ hEmpty j)
    (huZero : sigma.u j = 0) :
    semisimpleCharacterSet hp hf chars
        (sigma.theta hf j ⟨by rw [huZero]; omega, by
          rcases (pin.preliminaries hp3 hsubset hEmpty hMinimal hNe).2.1 j
              hPrev hCurrent with ⟨length, _, _, hZero⟩
          simpa using hZero 1 (by omega) (by omega)⟩) ⊆
      semisimpleCharacterSet hp hf chars sigma' := by
  rcases (pin.preliminaries hp3 hsubset hEmpty hMinimal hNe).2.1 j hPrev
      hCurrent with ⟨length, hPositive, hEnd, hZero⟩
  apply pin.pb_theta_support_subset hp3 hsubset j length hPrev hPositive hEnd
  intro k hk
  by_cases hkZero : k = 0
  · subst k
    simpa using huZero
  · exact hZero k (Nat.one_le_iff_ne_zero.mpr hkZero) hk

/-- If a negative carry is bounded below by `-2`, the following carry is
bounded by `2`, the following source coordinate is zero, and the target
coordinate is `p`-bounded, then the carry cannot be `-2`.  This is the local
arithmetic step used to normalize the interior of the case-(N.a) string. -/
theorem naNegativeCarryStep {p : Nat} (hp3 : 3 ≤ p)
    {xPrev xNext epsilon target : Int}
    (hxPrevLower : -2 ≤ xPrev) (hxPrevNegative : xPrev < 0)
    (hxNextBound : |xNext| ≤ 2)
    (hTargetLower : 0 ≤ target) (hTargetUpper : target ≤ p)
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hEquation : epsilon * target = (p : Int) * xPrev - xNext) :
    xPrev = -1 := by
  rcases abs_le.mp hxNextBound with ⟨hxNextLower, hxNextUpper⟩
  have hxPrev : xPrev = -2 ∨ xPrev = -1 := by omega
  rcases hxPrev with rfl | rfl
  · rcases hEpsilon with rfl | rfl <;> norm_num at hEquation <;> omega
  · rfl

/-- Along the negative carry string in case (N.a), every carry preceding a
zero source coordinate is `-1`; at the terminal position the sharp carry
bound leaves exactly `-1` and `-2`. -/
theorem naNegativeString_normalize {p length : Nat} (hp3 : 3 ≤ p)
    (x epsilon target : Nat → Int)
    (hNegative : ∀ i, i ≤ length → x i < 0)
    (hBound : ∀ i, i ≤ length → |x i| ≤ 2)
    (hTargetLower : ∀ i, i < length → 0 ≤ target i)
    (hTargetUpper : ∀ i, i < length → target i ≤ p)
    (hEpsilon : ∀ i, i < length → epsilon i = 1 ∨ epsilon i = -1)
    (hEquation : ∀ i, i < length →
      epsilon i * target i = (p : Int) * x i - x (i + 1)) :
    (∀ i, i < length → x i = -1) ∧
      (x length = -1 ∨ x length = -2) := by
  constructor
  · intro i hi
    exact naNegativeCarryStep hp3
      (abs_le.mp (hBound i (by omega))).1 (hNegative i (by omega))
      (hBound (i + 1) (by omega)) (hTargetLower i hi) (hTargetUpper i hi)
      (hEpsilon i hi) (hEquation i hi)
  · have hxLower := (abs_le.mp (hBound length (by omega))).1
    have hxNegative := hNegative length (by omega)
    omega

/-- A nonzero carry string following a zero carry cannot wrap around the
cyclic index set.  This is the no-wrap inequality used for both immediate
telescopes in case (N.a). -/
theorem naNegativeString_length_lt_period {f length : Nat} (hf : 2 ≤ f)
    (start : ZMod f) (x : ZMod f → Int) (hStart : x start = 0)
    (hNonzero : ∀ k, 1 ≤ k → k ≤ length + 1 →
      x (start + (k : ZMod f)) ≠ 0) :
    length + 1 < f := by
  by_contra hLength
  have hfUpper : f ≤ length + 1 := Nat.le_of_not_gt hLength
  have hfPositive : 1 ≤ f := by omega
  have hAtPeriod := hNonzero f hfPositive hfUpper
  have hIndex : start + (f : ZMod f) = start := by simp
  rw [hIndex, hStart] at hAtPeriod
  exact hAtPeriod rfl

/-- On a finite zero-coordinate string, the paired-carry alternative cannot
switch between its zero-sum and zero-difference branches: a switch would make
both paired quantities vanish at a shared nonzero base carry. -/
theorem naPairedZeroAlternative_propagates {length : Nat}
    (x s d : Nat → Int)
    (hNonzero : ∀ k, 1 ≤ k → k ≤ length + 1 → x k ≠ 0)
    (hDecomp : ∀ k, k ≤ length + 1 → x k = s k - d k)
    (hAlternative : ∀ i, i ≤ length →
      (s i = 0 ∧ s (i + 1) = 0) ∨
        (d i = 0 ∧ d (i + 1) = 0)) :
    (∀ k, k ≤ length + 1 → s k = 0) ∨
      (∀ k, k ≤ length + 1 → d k = 0) := by
  have hZeroSumEdges :
      (s 0 = 0 ∧ s 1 = 0) →
        ∀ i, i ≤ length → s i = 0 ∧ s (i + 1) = 0 := by
    intro hStart i hi
    induction i with
    | zero => simpa using hStart
    | succ i ih =>
        have hPrev := ih (by omega)
        rcases hAlternative (i + 1) hi with hSum | hDiff
        · exact hSum
        · exfalso
          exact hNonzero (i + 1) (by omega) (by omega) (by
            rw [hDecomp (i + 1) (by omega), hPrev.2, hDiff.1]
            norm_num)
  have hZeroDiffEdges :
      (d 0 = 0 ∧ d 1 = 0) →
        ∀ i, i ≤ length → d i = 0 ∧ d (i + 1) = 0 := by
    intro hStart i hi
    induction i with
    | zero => simpa using hStart
    | succ i ih =>
        have hPrev := ih (by omega)
        rcases hAlternative (i + 1) hi with hSum | hDiff
        · exfalso
          exact hNonzero (i + 1) (by omega) (by omega) (by
            rw [hDecomp (i + 1) (by omega), hSum.1, hPrev.2]
            norm_num)
        · exact hDiff
  rcases hAlternative 0 (by omega) with hStart | hStart
  · left
    have hEdges := hZeroSumEdges hStart
    intro k hk
    by_cases hkZero : k = 0
    · simpa [hkZero] using hStart.1
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkZero
      exact (hEdges i (by omega)).2
  · right
    have hEdges := hZeroDiffEdges hStart
    intro k hk
    by_cases hkZero : k = 0
    · simpa [hkZero] using hStart.1
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkZero
      exact (hEdges i (by omega)).2

/-- Consequently, throughout the case-(N.a) zero-coordinate interval an
arbitrary profile's pinned carries agree uniformly with the empty-profile
carries or uniformly with their negatives. -/
theorem naPairedCarry_eq_or_eq_neg_on_zeroString {length : Nat}
    (x xProfile s d : Nat → Int)
    (hNonzero : ∀ k, 1 ≤ k → k ≤ length + 1 → x k ≠ 0)
    (hBaseDecomp : ∀ k, k ≤ length + 1 → x k = s k - d k)
    (hProfileDecomp : ∀ k, k ≤ length + 1 →
      xProfile k = s k + d k)
    (hAlternative : ∀ i, i ≤ length →
      (s i = 0 ∧ s (i + 1) = 0) ∨
        (d i = 0 ∧ d (i + 1) = 0)) :
    (∀ k, k ≤ length + 1 → xProfile k = x k) ∨
      (∀ k, k ≤ length + 1 → xProfile k = -x k) := by
  rcases naPairedZeroAlternative_propagates x s d hNonzero hBaseDecomp
      hAlternative with hSum | hDiff
  · right
    intro k hk
    rw [hProfileDecomp k hk, hBaseDecomp k hk, hSum k hk]
    ring
  · left
    intro k hk
    rw [hProfileDecomp k hk, hBaseDecomp k hk, hDiff k hk]
    ring

/-- The niveau-one pinned carries realize the abstract no-switch argument on
the case-(N.a) zero-coordinate string.  Thus every compatible profile carry
is uniformly the empty-profile carry or uniformly its negative throughout
the string, including its two endpoints. -/
theorem niveauOne_naPairedCarry_eq_or_eq_neg_on_zeroString
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈
      compatibleProfiles hp hf chars sigma sigma')
    (j : ZMod f)
    (hBaseNonzero : ∀ k, 1 ≤ k → k ≤ length + 1 →
      pin.pinnedNiveauOneCarry ∅ hEmpty (j + (k : ZMod f)) ≠ 0)
    (hSourceZero : ∀ i, i ≤ length →
      sigma.u (j + ((i + 1 : Nat) : ZMod f)) = 0) :
    (∀ k, k ≤ length + 1 →
        pin.pinnedNiveauOneCarry J hJ (j + (k : ZMod f)) =
          pin.pinnedNiveauOneCarry ∅ hEmpty (j + (k : ZMod f))) ∨
      (∀ k, k ≤ length + 1 →
        pin.pinnedNiveauOneCarry J hJ (j + (k : ZMod f)) =
          -pin.pinnedNiveauOneCarry ∅ hEmpty (j + (k : ZMod f))) := by
  have hBounds :=
    (pin.pairedCarry_bounds_or_exception hp3 hEmpty (.niveauOne J) hJ).resolve_right
      hNotExceptional
  apply naPairedCarry_eq_or_eq_neg_on_zeroString
    (fun k ↦ pin.pinnedNiveauOneCarry ∅ hEmpty (j + (k : ZMod f)))
    (fun k ↦ pin.pinnedNiveauOneCarry J hJ (j + (k : ZMod f)))
    (fun k ↦ pin.pairedCarrySum hEmpty (.niveauOne J) hJ
      (j + (k : ZMod f)))
    (fun k ↦ pin.pairedCarryDifference hEmpty (.niveauOne J) hJ
      (j + (k : ZMod f)))
  · exact hBaseNonzero
  · intro k hk
    have hSum := pin.two_mul_pairedCarrySum hEmpty (.niveauOne J) hJ
      (j + (k : ZMod f))
    have hDifference := pin.two_mul_pairedCarryDifference hEmpty
      (.niveauOne J) hJ (j + (k : ZMod f))
    simp only [sameNiveauCarry, baseCarryAt] at hSum hDifference
    omega
  · intro k hk
    have hSum := pin.two_mul_pairedCarrySum hEmpty (.niveauOne J) hJ
      (j + (k : ZMod f))
    have hDifference := pin.two_mul_pairedCarryDifference hEmpty
      (.niveauOne J) hJ (j + (k : ZMod f))
    simp only [sameNiveauCarry, baseCarryAt] at hSum hDifference
    omega
  · intro i hi
    have hPred :
        j + ((i + 1 : Nat) : ZMod f) - 1 = j + (i : ZMod f) := by
      push_cast
      ring
    have hu : sigma.u (j + ((i + 1 : Nat) : ZMod f)) = 0 :=
      hSourceZero i hi
    by_cases hmem : j + ((i + 1 : Nat) : ZMod f) ∈ J
    · rcases (pin.niveauOnePairedCarryAlternative_normalized hEmpty J hJ
          (j + ((i + 1 : Nat) : ZMod f))).1 hmem with hSum | hDifference
      · left
        rw [hPred] at hSum
        exact boundedHomogeneousPair_eq_zero hp3
          (hBounds.1 (j + (i : ZMod f)))
          (hBounds.1 (j + ((i + 1 : Nat) : ZMod f))) hSum
      · right
        simp only [hu, Nat.cast_zero] at hDifference
        rw [hPred] at hDifference
        exact boundedHomogeneousPair_eq_zero hp3
          (hBounds.2 (j + (i : ZMod f)))
          (hBounds.2 (j + ((i + 1 : Nat) : ZMod f)))
          (by omega)
    · rcases (pin.niveauOnePairedCarryAlternative_normalized hEmpty J hJ
          (j + ((i + 1 : Nat) : ZMod f))).2 hmem with hSum | hDifference
      · left
        rw [hu, Nat.cast_zero, neg_zero] at hSum
        rw [hPred] at hSum
        exact boundedHomogeneousPair_eq_zero hp3
          (hBounds.1 (j + (i : ZMod f)))
          (hBounds.1 (j + ((i + 1 : Nat) : ZMod f))) (by omega)
      · right
        rw [hPred] at hDifference
        exact boundedHomogeneousPair_eq_zero hp3
          (hBounds.2 (j + (i : ZMod f)))
          (hBounds.2 (j + ((i + 1 : Nat) : ZMod f))) hDifference

/-- The same no-switch specialization on the doubled index set.  The empty
niveau-one carry is read periodically, exactly as in the manuscript's
comparison with an arbitrary niveau-two profile. -/
theorem niveauTwo_naPairedCarry_eq_or_eq_neg_on_zeroString
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (a : ZMod (2 * f))
    (hBaseNonzero : ∀ k, 1 ≤ k → k ≤ length + 1 →
      pin.pinnedNiveauOneCarry ∅ hEmpty
        (periodicIndex hf (a + (k : ZMod (2 * f)))) ≠ 0)
    (hSourceZero : ∀ i, i ≤ length →
      sigma.periodicU hf (a + ((i + 1 : Nat) : ZMod (2 * f))) = 0) :
    (∀ k, k ≤ length + 1 →
        pin.pinnedNiveauTwoCarry J hComplementary hJ
            (a + (k : ZMod (2 * f))) =
          pin.pinnedNiveauOneCarry ∅ hEmpty
            (periodicIndex hf (a + (k : ZMod (2 * f))))) ∨
      (∀ k, k ≤ length + 1 →
        pin.pinnedNiveauTwoCarry J hComplementary hJ
            (a + (k : ZMod (2 * f))) =
          -pin.pinnedNiveauOneCarry ∅ hEmpty
            (periodicIndex hf (a + (k : ZMod (2 * f))))) := by
  have hBounds :=
    (pin.pairedCarry_bounds_or_exception hp3 hEmpty
      (.niveauTwo J hComplementary) hJ).resolve_right hNotExceptional
  apply naPairedCarry_eq_or_eq_neg_on_zeroString
    (fun k ↦ pin.pinnedNiveauOneCarry ∅ hEmpty
      (periodicIndex hf (a + (k : ZMod (2 * f)))))
    (fun k ↦ pin.pinnedNiveauTwoCarry J hComplementary hJ
      (a + (k : ZMod (2 * f))))
    (fun k ↦ pin.pairedCarrySum hEmpty (.niveauTwo J hComplementary) hJ
      (a + (k : ZMod (2 * f))))
    (fun k ↦ pin.pairedCarryDifference hEmpty
      (.niveauTwo J hComplementary) hJ (a + (k : ZMod (2 * f))))
  · exact hBaseNonzero
  · intro k hk
    have hSum := pin.two_mul_pairedCarrySum hEmpty
      (.niveauTwo J hComplementary) hJ (a + (k : ZMod (2 * f)))
    have hDifference := pin.two_mul_pairedCarryDifference hEmpty
      (.niveauTwo J hComplementary) hJ (a + (k : ZMod (2 * f)))
    simp only [sameNiveauCarry, baseCarryAt] at hSum hDifference
    omega
  · intro k hk
    have hSum := pin.two_mul_pairedCarrySum hEmpty
      (.niveauTwo J hComplementary) hJ (a + (k : ZMod (2 * f)))
    have hDifference := pin.two_mul_pairedCarryDifference hEmpty
      (.niveauTwo J hComplementary) hJ (a + (k : ZMod (2 * f)))
    simp only [sameNiveauCarry, baseCarryAt] at hSum hDifference
    omega
  · intro i hi
    have hPred : a + ((i + 1 : Nat) : ZMod (2 * f)) - 1 =
        a + (i : ZMod (2 * f)) := by
      push_cast
      ring
    have hu : sigma.periodicU hf
        (a + ((i + 1 : Nat) : ZMod (2 * f))) = 0 := hSourceZero i hi
    by_cases hmem : a + ((i + 1 : Nat) : ZMod (2 * f)) ∈ J
    · rcases (pin.niveauTwoPairedCarryAlternative_normalized hEmpty J
          hComplementary hJ (a + ((i + 1 : Nat) : ZMod (2 * f)))).1 hmem with
          hSum | hDifference
      · left
        rw [hPred] at hSum
        exact boundedHomogeneousPair_eq_zero hp3
          (hBounds.1 (a + (i : ZMod (2 * f))))
          (hBounds.1 (a + ((i + 1 : Nat) : ZMod (2 * f)))) hSum
      · right
        simp only [hu, Nat.cast_zero] at hDifference
        rw [hPred] at hDifference
        exact boundedHomogeneousPair_eq_zero hp3
          (hBounds.2 (a + (i : ZMod (2 * f))))
          (hBounds.2 (a + ((i + 1 : Nat) : ZMod (2 * f))))
          (by omega)
    · rcases (pin.niveauTwoPairedCarryAlternative_normalized hEmpty J
          hComplementary hJ (a + ((i + 1 : Nat) : ZMod (2 * f)))).2 hmem with
          hSum | hDifference
      · left
        rw [hu, Nat.cast_zero, neg_zero] at hSum
        rw [hPred] at hSum
        exact boundedHomogeneousPair_eq_zero hp3
          (hBounds.1 (a + (i : ZMod (2 * f))))
          (hBounds.1 (a + ((i + 1 : Nat) : ZMod (2 * f)))) (by omega)
      · right
        rw [hPred] at hDifference
        exact boundedHomogeneousPair_eq_zero hp3
          (hBounds.2 (a + (i : ZMod (2 * f))))
          (hBounds.2 (a + ((i + 1 : Nat) : ZMod (2 * f)))) hDifference

/-- For a hard niveau-one profile, toggling the coordinate immediately after
the case-(N.a) zero string produces the manuscript's profile `J^-`.  It is
compatible, omits the toggled coordinate, and its actual pinned carry is
uniformly the empty-profile carry or its negative along the whole string.
Consequently, outside the easy terminal value `-1`, its terminal carry is one
of `1`, `-2`, and `2`. -/
theorem niveauOne_naToggledProfileCarryDichotomy
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hNoncritical : sigma' ≠ PhantomWeight.critical p f sigma'.t)
    (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (start : ZMod f) (J : Set (ZMod f))
    (hJSuccessor : start + (length + 2 : Nat) ∈ J)
    (hBaseNonzero : ∀ k, 1 ≤ k → k ≤ length + 1 →
      pin.pinnedNiveauOneCarry ∅ hEmpty (start + (k : ZMod f)) ≠ 0)
    (hSourceZero : ∀ i, i ≤ length →
      sigma.u (start + ((i + 1 : Nat) : ZMod f)) = 0)
    (hBaseTerminal :
      pin.pinnedNiveauOneCarry ∅ hEmpty
          (start + (length + 1 : Nat)) = -1 ∨
        pin.pinnedNiveauOneCarry ∅ hEmpty
          (start + (length + 1 : Nat)) = -2) :
    ∃ hJMinus : Profile.niveauOne
          (symmDiff J {start + (length + 2 : Nat)}) ∈
        compatibleProfiles hp hf chars sigma sigma',
      start + (length + 2 : Nat) ∉
          symmDiff J {start + (length + 2 : Nat)} ∧
        ((∀ k, k ≤ length + 1 →
            pin.pinnedNiveauOneCarry
                (symmDiff J {start + (length + 2 : Nat)}) hJMinus
                (start + (k : ZMod f)) =
              pin.pinnedNiveauOneCarry ∅ hEmpty
                (start + (k : ZMod f))) ∨
          (∀ k, k ≤ length + 1 →
            pin.pinnedNiveauOneCarry
                (symmDiff J {start + (length + 2 : Nat)}) hJMinus
                (start + (k : ZMod f)) =
              -pin.pinnedNiveauOneCarry ∅ hEmpty
                (start + (k : ZMod f)))) ∧
        (pin.pinnedNiveauOneCarry
              (symmDiff J {start + (length + 2 : Nat)}) hJMinus
              (start + (length + 1 : Nat)) ≠ -1 →
          pin.pinnedNiveauOneCarry
                (symmDiff J {start + (length + 2 : Nat)}) hJMinus
                (start + (length + 1 : Nat)) = 1 ∨
            pin.pinnedNiveauOneCarry
                (symmDiff J {start + (length + 2 : Nat)}) hJMinus
                (start + (length + 1 : Nat)) = -2 ∨
            pin.pinnedNiveauOneCarry
                (symmDiff J {start + (length + 2 : Nat)}) hJMinus
                (start + (length + 1 : Nat)) = 2) := by
  classical
  let JMinus : Set (ZMod f) :=
    symmDiff J {start + (length + 2 : Nat)}
  let hJMinus : Profile.niveauOne JMinus ∈
      compatibleProfiles hp hf chars sigma sigma' :=
    mem_compatibleProfiles_of_subset_of_ne_critical hp3 hf chars sigma
      sigma' hsubset hNoncritical (.niveauOne JMinus)
  have hJSuccessor' : start + ((length : ZMod f) + 2) ∈ J := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hJSuccessor
  have hJMinusSuccessor : start + (length + 2 : Nat) ∉ JMinus := by
    dsimp only [JMinus]
    simp only [Set.mem_symmDiff, Set.mem_singleton_iff]
    tauto
  have hDichotomy :=
    pin.niveauOne_naPairedCarry_eq_or_eq_neg_on_zeroString hp3
      hNotExceptional hEmpty JMinus hJMinus start hBaseNonzero hSourceZero
  refine ⟨hJMinus, hJMinusSuccessor, hDichotomy, ?_⟩
  intro hNotNegOne
  rcases hDichotomy with hSame | hNegative
  · have hTerminal := hSame (length + 1) (by omega)
    rcases hBaseTerminal with hBaseTerminal | hBaseTerminal
    · exfalso
      apply hNotNegOne
      simpa only [JMinus] using hTerminal.trans hBaseTerminal
    · exact Or.inr (Or.inl (by
        simpa only [JMinus] using hTerminal.trans hBaseTerminal))
  · have hTerminal := hNegative (length + 1) (by omega)
    rcases hBaseTerminal with hBaseTerminal | hBaseTerminal
    · exact Or.inl (by
        have hValue :
            pin.pinnedNiveauOneCarry JMinus hJMinus
                (start + (length + 1 : Nat)) = 1 := by
          calc
            _ = -pin.pinnedNiveauOneCarry ∅ hEmpty
                (start + (length + 1 : Nat)) := hTerminal
            _ = 1 := by rw [hBaseTerminal]; norm_num
        simpa only [JMinus] using hValue)
    · exact Or.inr (Or.inr (by
        have hValue :
            pin.pinnedNiveauOneCarry JMinus hJMinus
                (start + (length + 1 : Nat)) = 2 := by
          calc
            _ = -pin.pinnedNiveauOneCarry ∅ hEmpty
                (start + (length + 1 : Nat)) := hTerminal
            _ = 2 := by rw [hBaseTerminal]; norm_num
        simpa only [JMinus] using hValue))

/-- The doubled-index version constructs the complementary periodic toggle
of a hard niveau-two profile.  The toggle remains compatible and
complementary, omits the chosen lift, and satisfies the same actual pinned
carry dichotomy and terminal classification as in niveau one. -/
theorem niveauTwo_naToggledProfileCarryDichotomy
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hNoncritical : sigma' ≠ PhantomWeight.critical p f sigma'.t)
    (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (start : ZMod (2 * f)) (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJSuccessor : start + (length + 2 : Nat) ∈ J)
    (hBaseNonzero : ∀ k, 1 ≤ k → k ≤ length + 1 →
      pin.pinnedNiveauOneCarry ∅ hEmpty
        (periodicIndex hf (start + (k : ZMod (2 * f)))) ≠ 0)
    (hSourceZero : ∀ i, i ≤ length →
      sigma.periodicU hf
        (start + ((i + 1 : Nat) : ZMod (2 * f))) = 0)
    (hBaseTerminal :
      pin.pinnedNiveauOneCarry ∅ hEmpty
          (periodicIndex hf (start + (length + 1 : Nat))) = -1 ∨
        pin.pinnedNiveauOneCarry ∅ hEmpty
          (periodicIndex hf (start + (length + 1 : Nat))) = -2) :
    ∃ (hMinusComplementary : ∀ i,
          i ∈ symmDiff J
              (periodicIndexSet hf
                {periodicIndex hf (start + (length + 2 : Nat))}) ↔
            i + f ∉ symmDiff J
              (periodicIndexSet hf
                {periodicIndex hf (start + (length + 2 : Nat))}))
      (hJMinus : Profile.niveauTwo
          (symmDiff J
            (periodicIndexSet hf
              {periodicIndex hf (start + (length + 2 : Nat))}))
          hMinusComplementary ∈
        compatibleProfiles hp hf chars sigma sigma'),
      start + (length + 2 : Nat) ∉
          symmDiff J
            (periodicIndexSet hf
              {periodicIndex hf (start + (length + 2 : Nat))}) ∧
        ((∀ k, k ≤ length + 1 →
            pin.pinnedNiveauTwoCarry
                (symmDiff J
                  (periodicIndexSet hf
                    {periodicIndex hf (start + (length + 2 : Nat))}))
                hMinusComplementary hJMinus
                (start + (k : ZMod (2 * f))) =
              pin.pinnedNiveauOneCarry ∅ hEmpty
                (periodicIndex hf (start + (k : ZMod (2 * f))))) ∨
          (∀ k, k ≤ length + 1 →
            pin.pinnedNiveauTwoCarry
                (symmDiff J
                  (periodicIndexSet hf
                    {periodicIndex hf (start + (length + 2 : Nat))}))
                hMinusComplementary hJMinus
                (start + (k : ZMod (2 * f))) =
              -pin.pinnedNiveauOneCarry ∅ hEmpty
                (periodicIndex hf (start + (k : ZMod (2 * f)))))) ∧
        (pin.pinnedNiveauTwoCarry
              (symmDiff J
                (periodicIndexSet hf
                  {periodicIndex hf (start + (length + 2 : Nat))}))
              hMinusComplementary hJMinus
              (start + (length + 1 : Nat)) ≠ -1 →
          pin.pinnedNiveauTwoCarry
                (symmDiff J
                  (periodicIndexSet hf
                    {periodicIndex hf (start + (length + 2 : Nat))}))
                hMinusComplementary hJMinus
                (start + (length + 1 : Nat)) = 1 ∨
            pin.pinnedNiveauTwoCarry
                (symmDiff J
                  (periodicIndexSet hf
                    {periodicIndex hf (start + (length + 2 : Nat))}))
                hMinusComplementary hJMinus
                (start + (length + 1 : Nat)) = -2 ∨
            pin.pinnedNiveauTwoCarry
                (symmDiff J
                  (periodicIndexSet hf
                    {periodicIndex hf (start + (length + 2 : Nat))}))
                hMinusComplementary hJMinus
                (start + (length + 1 : Nat)) = 2) := by
  classical
  let T : Set (ZMod (2 * f)) := periodicIndexSet hf
    {periodicIndex hf (start + (length + 2 : Nat))}
  let JMinus : Set (ZMod (2 * f)) := symmDiff J T
  have hTPeriodic (i : ZMod (2 * f)) : i ∈ T ↔ i + f ∈ T := by
    simp [T, periodicIndexSet, periodicIndex_add_half]
  let hMinusComplementary : ∀ i, i ∈ JMinus ↔ i + f ∉ JMinus := by
    intro i
    simp only [JMinus, Set.mem_symmDiff]
    have hJi := hComplementary i
    have hTi := hTPeriodic i
    tauto
  let hJMinus : Profile.niveauTwo JMinus hMinusComplementary ∈
      compatibleProfiles hp hf chars sigma sigma' :=
    mem_compatibleProfiles_of_subset_of_ne_critical hp3 hf chars sigma
      sigma' hsubset hNoncritical (.niveauTwo JMinus hMinusComplementary)
  have hSuccessorT : start + (length + 2 : Nat) ∈ T := by
    simp [T, periodicIndexSet]
  have hJMinusSuccessor : start + (length + 2 : Nat) ∉ JMinus := by
    simp only [JMinus, Set.mem_symmDiff]
    tauto
  have hDichotomy :=
    pin.niveauTwo_naPairedCarry_eq_or_eq_neg_on_zeroString hp3
      hNotExceptional hEmpty JMinus hMinusComplementary hJMinus start
      hBaseNonzero hSourceZero
  refine ⟨hMinusComplementary, hJMinus, hJMinusSuccessor, hDichotomy, ?_⟩
  intro hNotNegOne
  rcases hDichotomy with hSame | hNegative
  · have hTerminal := hSame (length + 1) (by omega)
    rcases hBaseTerminal with hBaseTerminal | hBaseTerminal
    · exfalso
      apply hNotNegOne
      simpa only [JMinus, T] using hTerminal.trans hBaseTerminal
    · exact Or.inr (Or.inl (by
        simpa only [JMinus, T] using hTerminal.trans hBaseTerminal))
  · have hTerminal := hNegative (length + 1) (by omega)
    rcases hBaseTerminal with hBaseTerminal | hBaseTerminal
    · exact Or.inl (by
        have hValue :
            pin.pinnedNiveauTwoCarry JMinus hMinusComplementary hJMinus
                (start + (length + 1 : Nat)) = 1 := by
          calc
            _ = -pin.pinnedNiveauOneCarry ∅ hEmpty
                (periodicIndex hf (start + (length + 1 : Nat))) := hTerminal
            _ = 1 := by rw [hBaseTerminal]; norm_num
        simpa only [JMinus, T] using hValue)
    · exact Or.inr (Or.inr (by
        have hValue :
            pin.pinnedNiveauTwoCarry JMinus hMinusComplementary hJMinus
                (start + (length + 1 : Nat)) = 2 := by
          calc
            _ = -pin.pinnedNiveauOneCarry ∅ hEmpty
                (periodicIndex hf (start + (length + 1 : Nat))) := hTerminal
            _ = 2 := by rw [hBaseTerminal]; norm_num
        simpa only [JMinus, T] using hValue))

/-- If the carry immediately before the case-(N.a) zero string vanishes, the
weighted target-sign sum over the string is the negative terminal carry times
the terminal inverse-power weight. This is the first telescope immediately
before equation `eq:Na-eq`. -/
theorem naCarryIntervalWeightedSum {p n length : Nat}
    (hp : 1 ≤ p) (hn : 2 ≤ n) (j : ZMod n) (x : Nat → Int)
    (hStart : x 0 = 0) :
    (∑ k ∈ Finset.range (length + 1),
        (↑((p : Int) * x k - x (k + 1)) : ZMod (p ^ n - 1)) *
          inversePower p n hn (j + (k + 1 : Nat))) =
      -(x (length + 1) : ZMod (p ^ n - 1)) *
        inversePower p n hn (j + (length + 1 : Nat)) := by
  rw [pbCarryIntervalWeightedSum hp hn j x, hStart]
  simp

/-- Extending the case-(N.a) telescope by the first positive source
coordinate cancels the preceding carry and leaves the source coordinate minus
the new terminal carry. This is the second weighted target-sign identity
immediately before equation `eq:Na-eq`. -/
theorem naCarryIntervalWeightedSum_withEndpoint {p n length : Nat}
    (hp : 1 ≤ p) (hn : 2 ≤ n) (j : ZMod n) (x : Nat → Int)
    (u : Int) (hStart : x 0 = 0) :
    (∑ k ∈ Finset.range (length + 1),
        (↑((p : Int) * x k - x (k + 1)) : ZMod (p ^ n - 1)) *
          inversePower p n hn (j + (k + 1 : Nat))) +
        (↑(u + (p : Int) * x (length + 1) - x (length + 2)) :
            ZMod (p ^ n - 1)) *
          inversePower p n hn (j + (length + 2 : Nat)) =
      (↑(u - x (length + 2)) : ZMod (p ^ n - 1)) *
        inversePower p n hn (j + (length + 2 : Nat)) := by
  rw [naCarryIntervalWeightedSum hp hn j x hStart]
  have hRecurrence := inversePower_succ p n hp hn
    (j + (length + 1 : Nat))
  have hIndex : j + (length + 1 : Nat) + 1 =
      j + (length + 2 : Nat) := by
    push_cast
    ring
  rw [hIndex] at hRecurrence
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  rw [← hRecurrence]
  ring

/-- A non-wrapping signed interval whose interior coordinates satisfy the
homogeneous carry recurrence and whose endpoint has one additional source
term telescopes to that source term minus the terminal carry.  This packages
the second immediate telescope in case (N.a) independently of the niveau. -/
theorem naSignedIntervalWeightedSum_withEndpoint {p n length : Nat}
    (hp : 1 ≤ p) (hn : 2 ≤ n) (start : ZMod n) (x : Nat → Int)
    (v : ZMod n → Int) (u : Int) (hLength : length + 2 < n)
    (hInterior : ∀ k, k ≤ length →
      v (start + (k + 1 : Nat)) = (p : Int) * x k - x (k + 1))
    (hEndpoint : v (start + (length + 2 : Nat)) =
      u + (p : Int) * x (length + 1) - x (length + 2))
    (hStart : x 0 = 0) :
    translationExponent p n hn (fun i ↦
        (↑(paCyclicInterval start (length + 1)) : Set (ZMod n)).indicator
          (fun _ ↦ (1 : Int)) i * v i) =
      (↑(u - x (length + 2)) : ZMod (p ^ n - 1)) *
        inversePower p n hn (start + (length + 2 : Nat)) := by
  rw [translationExponent_paCyclicInterval hn start hLength]
  rw [show length + 1 + 1 = length + 2 by omega, Finset.sum_range_succ]
  calc
    (∑ k ∈ Finset.range (length + 1),
          (v (start + (k + 1 : Nat)) : ZMod (p ^ n - 1)) *
            inversePower p n hn (start + (k + 1 : Nat))) +
        (v (start + (length + 1 + 1 : Nat)) : ZMod (p ^ n - 1)) *
          inversePower p n hn (start + (length + 1 + 1 : Nat)) =
      (∑ k ∈ Finset.range (length + 1),
          (↑((p : Int) * x k - x (k + 1)) : ZMod (p ^ n - 1)) *
            inversePower p n hn (start + (k + 1 : Nat))) +
        (↑(u + (p : Int) * x (length + 1) - x (length + 2)) :
            ZMod (p ^ n - 1)) *
          inversePower p n hn (start + (length + 2 : Nat)) := by
      congr 1
      · apply Finset.sum_congr rfl
        intro k hk
        rw [hInterior k (by
          have hk' := Finset.mem_range.mp hk
          omega)]
      · have hIndex : start + (length + 1 + 1 : Nat) =
            start + (length + 2 : Nat) := by
          push_cast
          ring
        rw [hIndex, hEndpoint]
    _ = (↑(u - x (length + 2)) : ZMod (p ^ n - 1)) *
          inversePower p n hn (start + (length + 2 : Nat)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        naCarryIntervalWeightedSum_withEndpoint hp hn start x u hStart

/-- If the interval through the first positive case-(N.a) coordinate wrapped
once around the cyclic index set, that endpoint would be the initial
zero-carry coordinate.  The equation `u - x = p` would then contradict the
strict `p`-bound on the endpoint source coordinate. -/
theorem naEndpointP_length_lt_period {p f length : Nat}
    (start : ZMod f) (u : ZMod f → Nat) (x : ZMod f → Int)
    (hPrefix : length + 1 < f)
    (huStrict : u (start + (length + 2 : Nat)) < p)
    (hStart : x start = 0)
    (hEndpoint : (u (start + (length + 2 : Nat)) : Int) -
      x (start + (length + 2 : Nat)) = p) :
    length + 2 < f := by
  by_contra hNotLength
  have hLengthEq : length + 2 = f := by omega
  have hIndex : start + (length + 2 : Nat) = start := by
    rw [hLengthEq]
    simp
  have hEndpoint' := hEndpoint
  rw [hIndex, hStart] at hEndpoint'
  have huStrict' : (u (start + (length + 2 : Nat)) : Int) < p := by
    exact_mod_cast huStrict
  rw [hIndex] at huStrict'
  omega

/-- In the first immediate case-(N.a) branch at niveau one, a zero carry
before the source zero string and terminal carry `-1` make the signed target
interval contribute exactly the inverse power at its terminal index. -/
theorem niveauOne_naTerminalNegOneSignedIntervalWeightedSum
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈
      compatibleProfiles hp hf chars sigma sigma')
    (start : ZMod f) (hLength : length + 1 < f)
    (hSourceZero : ∀ k, k ≤ length →
      sigma.u (start + (k + 1 : Nat)) = 0)
    (hStart : pin.pinnedNiveauOneCarry J hJ start = 0)
    (hEnd : pin.pinnedNiveauOneCarry J hJ
      (start + (length + 1 : Nat)) = -1) :
    translationExponent p f hf (fun i ↦
        (↑(paCyclicInterval start length) : Set (ZMod f)).indicator
          (fun _ ↦ (1 : Int)) i *
            ((Profile.niveauOne (pin.niveauOneTarget J hJ)).sign i *
              (sigma'.u i : Int))) =
      inversePower p f hf (start + (length + 1 : Nat)) := by
  rw [translationExponent_paCyclicInterval hf start hLength]
  calc
    (∑ k ∈ Finset.range (length + 1),
        (↑((Profile.niveauOne (pin.niveauOneTarget J hJ)).sign
            (start + ((k + 1 : Nat) : ZMod f)) *
              (sigma'.u (start + ((k + 1 : Nat) : ZMod f)) : Int)) :
            ZMod (p ^ f - 1)) *
          inversePower p f hf (start + ((k + 1 : Nat) : ZMod f))) =
      ∑ k ∈ Finset.range (length + 1),
        (↑((p : Int) * pin.pinnedNiveauOneCarry J hJ
              (start + ((k : Nat) : ZMod f)) -
            pin.pinnedNiveauOneCarry J hJ
              (start + ((k + 1 : Nat) : ZMod f))) : ZMod (p ^ f - 1)) *
          inversePower p f hf
            (start + ((k + 1 : Nat) : ZMod f)) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hEquation := pin.niveauOne_paCarryEquation J hJ
        (start + ((k + 1 : Nat) : ZMod f))
        (hSourceZero k (by
          have hk' := Finset.mem_range.mp hk
          omega))
      have hPred : start + ((k + 1 : Nat) : ZMod f) - 1 =
          start + ((k : Nat) : ZMod f) := by
        push_cast
        ring
      rw [hPred] at hEquation
      rw [hEquation]
    _ = (pin.pinnedNiveauOneCarry J hJ start : ZMod (p ^ f - 1)) *
          inversePower p f hf start -
        (pin.pinnedNiveauOneCarry J hJ
            (start + (length + 1 : Nat)) : ZMod (p ^ f - 1)) *
          inversePower p f hf (start + (length + 1 : Nat)) := by
      simpa only [Nat.cast_zero, add_zero] using
        pbCarryIntervalWeightedSum (by omega : 1 ≤ p) hf start
          (fun k ↦ pin.pinnedNiveauOneCarry J hJ (start + (k : Nat)))
    _ = inversePower p f hf (start + (length + 1 : Nat)) := by
      rw [hStart, hEnd]
      norm_num

/-- The corresponding doubled-index signed telescope.  Periodic closure of
the chosen interval adds its terminal inverse power and subtracts the
half-period translate, giving the factor used by the niveau-two bridge. -/
theorem niveauTwo_naTerminalNegOneSignedPeriodicIntervalWeightedSum
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (start : ZMod (2 * f)) (hLength : length + 1 < f)
    (hSourceZero : ∀ k, k ≤ length →
      sigma.periodicU hf (start + (k + 1 : Nat)) = 0)
    (hStart : pin.pinnedNiveauTwoCarry J hComplementary hJ start = 0)
    (hEnd : pin.pinnedNiveauTwoCarry J hComplementary hJ
      (start + (length + 1 : Nat)) = -1) :
    translationExponent p (2 * f) (by omega) (fun i ↦
        (periodicIndexSet hf
            (↑(paCyclicInterval (periodicIndex hf start) length) :
              Set (ZMod f))).indicator (fun _ ↦ (1 : Int)) i *
          (Profile.niveauTwo (pin.niveauTwoTarget J hComplementary hJ)
              (pin.niveauTwoTarget_complementary J hComplementary hJ)).sign i *
            (sigma'.periodicU hf i : Int)) =
      niveauTwoFundamentalExponent p f hf
          (start + (length + 1 : Nat)) -
        niveauTwoFundamentalExponent p f hf
          (start + (length + 1 : Nat) + f) := by
  classical
  let K : Set (ZMod (2 * f)) := pin.niveauTwoTarget J hComplementary hJ
  let hK : ∀ i, i ∈ K ↔ i + f ∉ K :=
    pin.niveauTwoTarget_complementary J hComplementary hJ
  let T : Set (ZMod (2 * f)) := ↑(paCyclicInterval start length)
  let Tf : Set (ZMod (2 * f)) :=
    ↑(paCyclicInterval (start + (f : ZMod (2 * f))) length)
  have hPeriodic : periodicIndexSet hf
        (↑(paCyclicInterval (periodicIndex hf start) length) : Set (ZMod f)) =
      T ∪ Tf := by
    simpa only [T, Tf] using periodicIndexSet_paCyclicInterval hf start
  have hDisjoint : Disjoint T Tf := by
    simpa only [T, Tf] using paCyclicInterval_disjoint_add_half start hLength
  have hFirst := pin.niveauTwo_pbSignedIntervalWeightedSum_eq_endpoints J
    hComplementary hJ start (by omega : length + 1 < 2 * f) hSourceZero
  rw [hStart, hEnd] at hFirst
  norm_num at hFirst
  have hAnti := niveauTwoCarryEquation_antiPeriodic hp hf sigma sigma' J K
    hComplementary hK (pin.pinnedNiveauTwoCarry_spec J hComplementary hJ)
  have hStartHalf : pin.pinnedNiveauTwoCarry J hComplementary hJ
      (start + f) = 0 := by
    rw [hAnti start, hStart]
    norm_num
  have hEndHalf : pin.pinnedNiveauTwoCarry J hComplementary hJ
      (start + f + (length + 1 : Nat)) = 1 := by
    have hIndex : start + f + (length + 1 : Nat) =
        start + (length + 1 : Nat) + f := by
      push_cast
      ring
    rw [hIndex, hAnti (start + (length + 1 : Nat)), hEnd]
    norm_num
  have hSourceZeroHalf : ∀ k, k ≤ length →
      sigma.periodicU hf (start + f + (k + 1 : Nat)) = 0 := by
    intro k hk
    have hIndex : start + f + (k + 1 : Nat) =
        start + (k + 1 : Nat) + f := by
      push_cast
      ring
    rw [hIndex, PhantomWeight.periodicU, periodicIndex_add_half]
    simpa only [PhantomWeight.periodicU] using hSourceZero k hk
  have hHalf := pin.niveauTwo_pbSignedIntervalWeightedSum_eq_endpoints J
    hComplementary hJ (start + f) (by omega : length + 1 < 2 * f)
    hSourceZeroHalf
  rw [hStartHalf, hEndHalf] at hHalf
  norm_num at hHalf
  have hfun :
      (fun i : ZMod (2 * f) ↦
        ((T ∪ Tf).indicator (fun _ ↦ (1 : Int)) i) *
          (Profile.niveauTwo K hK).sign i *
            (sigma'.periodicU hf i : Int)) =
        (fun i : ZMod (2 * f) ↦
          T.indicator (fun _ ↦ (1 : Int)) i *
            ((Profile.niveauTwo K hK).sign i *
              (sigma'.periodicU hf i : Int))) +
        (fun i : ZMod (2 * f) ↦
          Tf.indicator (fun _ ↦ (1 : Int)) i *
            ((Profile.niveauTwo K hK).sign i *
              (sigma'.periodicU hf i : Int))) := by
    funext i
    by_cases hiT : i ∈ T
    · have hiTf : i ∉ Tf := fun hi ↦ Set.disjoint_left.mp hDisjoint hiT hi
      simp [Set.indicator, hiT, hiTf]
    · by_cases hiTf : i ∈ Tf <;> simp [Set.indicator, hiT, hiTf]
  rw [hPeriodic, hfun, translationExponent_add]
  change _ = _ at hFirst hHalf ⊢
  rw [hFirst, hHalf]
  simp only [Nat.cast_add, Nat.cast_one, sub_eq_add_neg]
  rw [show start + f + ((length : ZMod (2 * f)) + 1) =
    start + ((length : ZMod (2 * f)) + 1) + f by ring]

/-- In the second immediate case-(N.a) branch at niveau one, the source
endpoint minus its terminal carry is `p`.  Including that endpoint in the
signed target interval therefore telescopes to the inverse power at the
preceding coordinate. -/
theorem niveauOne_naEndpointPSignedIntervalWeightedSum
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈
      compatibleProfiles hp hf chars sigma sigma')
    (start : ZMod f) (hLength : length + 2 < f)
    (hEndpointNotMem : start + (length + 2 : Nat) ∉ J)
    (hSourceZero : ∀ k, k ≤ length →
      sigma.u (start + (k + 1 : Nat)) = 0)
    (hStart : pin.pinnedNiveauOneCarry J hJ start = 0)
    (hEndpoint :
      (sigma.u (start + (length + 2 : Nat)) : Int) -
          pin.pinnedNiveauOneCarry J hJ
            (start + (length + 2 : Nat)) = p) :
    translationExponent p f hf (fun i ↦
        (↑(paCyclicInterval start (length + 1)) : Set (ZMod f)).indicator
          (fun _ ↦ (1 : Int)) i *
            ((Profile.niveauOne (pin.niveauOneTarget J hJ)).sign i *
              (sigma'.u i : Int))) =
      inversePower p f hf (start + (length + 1 : Nat)) := by
  let endpoint : ZMod f := start + (length + 2 : Nat)
  let x : Nat → Int := fun k ↦
    pin.pinnedNiveauOneCarry J hJ (start + (k : Nat))
  let v : ZMod f → Int := fun i ↦
    (Profile.niveauOne (pin.niveauOneTarget J hJ)).sign i *
      (sigma'.u i : Int)
  have hInterior : ∀ k, k ≤ length →
      v (start + (k + 1 : Nat)) = (p : Int) * x k - x (k + 1) := by
    intro k hk
    have hEquation := pin.niveauOne_paCarryEquation J hJ
      (start + (k + 1 : Nat)) (hSourceZero k hk)
    have hPred : start + (k + 1 : Nat) - 1 = start + (k : Nat) := by
      push_cast
      ring
    rw [hPred] at hEquation
    simpa only [v, x] using hEquation
  have hEndpointEquation : v endpoint =
      (sigma.u endpoint : Int) + (p : Int) * x (length + 1) -
        x (length + 2) := by
    have hSourceSign : (Profile.niveauOne J).sign endpoint = 1 := by
      have hEndpointNotMem' : endpoint ∉ J := by
        simpa only [endpoint] using hEndpointNotMem
      simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set,
        hEndpointNotMem']
    have hRaw := pin.pinnedNiveauOneCarry_spec J hJ endpoint
    have hPred : endpoint - 1 = start + (length + 1 : Nat) := by
      simp only [endpoint]
      push_cast
      ring
    simp only [niveauOneCarryInput] at hRaw
    rw [hSourceSign, hPred] at hRaw
    norm_num at hRaw
    have hRaw' :
        (Profile.niveauOne (pin.niveauOneTarget J hJ)).sign endpoint *
              (sigma'.u endpoint : Int) - (sigma.u endpoint : Int) =
          (p : Int) * pin.pinnedNiveauOneCarry J hJ
              (start + (length + 1 : Nat)) -
            pin.pinnedNiveauOneCarry J hJ endpoint := by
      simpa only [Nat.cast_add, Nat.cast_one] using hRaw
    dsimp only [v, x]
    linear_combination hRaw'
  have hTel := naSignedIntervalWeightedSum_withEndpoint
    (by omega : 1 ≤ p) hf start x v (sigma.u endpoint : Int) hLength
    hInterior hEndpointEquation (by dsimp only [x]; simpa using hStart)
  have hEndpoint' : (sigma.u endpoint : Int) - x (length + 2) = p := by
    simpa only [endpoint, x] using hEndpoint
  rw [hEndpoint'] at hTel
  have hRecurrence := inversePower_succ p f (by omega : 1 ≤ p) hf
    (start + (length + 1 : Nat))
  have hIndex : start + (length + 1 : Nat) + 1 = endpoint := by
    simp only [endpoint]
    push_cast
    ring
  rw [hIndex] at hRecurrence
  change translationExponent p f hf (fun i ↦
      (↑(paCyclicInterval start (length + 1)) : Set (ZMod f)).indicator
        (fun _ ↦ (1 : Int)) i * v i) = _
  rw [hTel]
  simpa only [Int.cast_natCast] using hRecurrence

/-- The doubled-index version of the second immediate case-(N.a) telescope.
The chosen interval contributes the preceding fundamental exponent, while
its anti-periodic half-period translate contributes its negative. -/
theorem niveauTwo_naEndpointPSignedPeriodicIntervalWeightedSum
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (start : ZMod (2 * f)) (hLength : length + 2 < f)
    (hEndpointNotMem : start + (length + 2 : Nat) ∉ J)
    (hSourceZero : ∀ k, k ≤ length →
      sigma.periodicU hf (start + (k + 1 : Nat)) = 0)
    (hStart : pin.pinnedNiveauTwoCarry J hComplementary hJ start = 0)
    (hEndpoint :
      (sigma.periodicU hf (start + (length + 2 : Nat)) : Int) -
          pin.pinnedNiveauTwoCarry J hComplementary hJ
            (start + (length + 2 : Nat)) = p) :
    translationExponent p (2 * f) (by omega) (fun i ↦
        (periodicIndexSet hf
            (↑(paCyclicInterval (periodicIndex hf start) (length + 1)) :
              Set (ZMod f))).indicator (fun _ ↦ (1 : Int)) i *
          (Profile.niveauTwo (pin.niveauTwoTarget J hComplementary hJ)
              (pin.niveauTwoTarget_complementary J hComplementary hJ)).sign i *
            (sigma'.periodicU hf i : Int)) =
      niveauTwoFundamentalExponent p f hf
          (start + (length + 1 : Nat)) -
        niveauTwoFundamentalExponent p f hf
          (start + (length + 1 : Nat) + f) := by
  classical
  let K : Set (ZMod (2 * f)) := pin.niveauTwoTarget J hComplementary hJ
  let hK : ∀ i, i ∈ K ↔ i + f ∉ K :=
    pin.niveauTwoTarget_complementary J hComplementary hJ
  let prev : ZMod (2 * f) := start + (length + 1 : Nat)
  let endpoint : ZMod (2 * f) := start + (length + 2 : Nat)
  let v : ZMod (2 * f) → Int := fun i ↦
    (Profile.niveauTwo K hK).sign i * (sigma'.periodicU hf i : Int)
  let x : Nat → Int := fun k ↦
    pin.pinnedNiveauTwoCarry J hComplementary hJ (start + (k : Nat))
  have hInterior : ∀ k, k ≤ length →
      v (start + (k + 1 : Nat)) = (p : Int) * x k - x (k + 1) := by
    intro k hk
    have hEquation := pin.niveauTwo_paCarryEquation J hComplementary hJ
      (start + (k + 1 : Nat)) (hSourceZero k hk)
    have hPred : start + (k + 1 : Nat) - 1 = start + (k : Nat) := by
      push_cast
      ring
    rw [hPred] at hEquation
    simpa only [v, K, hK, x] using hEquation
  have hEndpointEquation : v endpoint =
      (sigma.periodicU hf endpoint : Int) +
          (p : Int) * x (length + 1) - x (length + 2) := by
    have hEndpointNotMem' : endpoint ∉ J := by
      simpa only [endpoint] using hEndpointNotMem
    have hSourceSign : (Profile.niveauTwo J hComplementary).sign endpoint = 1 := by
      simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set,
        hEndpointNotMem']
    have hRaw := pin.pinnedNiveauTwoCarry_spec J hComplementary hJ endpoint
    have hPred : endpoint - 1 = prev := by
      simp only [endpoint, prev]
      push_cast
      ring
    simp only [niveauTwoCarryInput] at hRaw
    rw [hSourceSign, hPred] at hRaw
    norm_num at hRaw
    have hRaw' :
        (Profile.niveauTwo K hK).sign endpoint *
              (sigma'.periodicU hf endpoint : Int) -
            (sigma.periodicU hf endpoint : Int) =
          (p : Int) * pin.pinnedNiveauTwoCarry J hComplementary hJ prev -
            pin.pinnedNiveauTwoCarry J hComplementary hJ endpoint := by
      simpa only [K, hK] using hRaw
    dsimp only [v, x]
    change (Profile.niveauTwo K hK).sign endpoint *
          (sigma'.periodicU hf endpoint : Int) =
        (sigma.periodicU hf endpoint : Int) +
          (p : Int) * pin.pinnedNiveauTwoCarry J hComplementary hJ prev -
            pin.pinnedNiveauTwoCarry J hComplementary hJ endpoint
    linear_combination hRaw'
  have hFirstTel := naSignedIntervalWeightedSum_withEndpoint
    (by omega : 1 ≤ p) (by omega : 2 ≤ 2 * f) start x v
      (sigma.periodicU hf endpoint : Int) (by omega : length + 2 < 2 * f)
      hInterior hEndpointEquation (by dsimp only [x]; simpa using hStart)
  have hEndpoint' :
      (sigma.periodicU hf endpoint : Int) - x (length + 2) = p := by
    simpa only [endpoint, x] using hEndpoint
  rw [hEndpoint'] at hFirstTel
  have hFirstRecurrence := niveauTwoFundamentalExponent_succ p f
    (by omega : 1 ≤ p) hf prev
  have hPrevSucc : prev + 1 = endpoint := by
    simp only [prev, endpoint]
    push_cast
    ring
  rw [hPrevSucc] at hFirstRecurrence
  have hFirst :
      translationExponent p (2 * f) (by omega) (fun i ↦
          (↑(paCyclicInterval start (length + 1)) :
            Set (ZMod (2 * f))).indicator (fun _ ↦ (1 : Int)) i * v i) =
        niveauTwoFundamentalExponent p f hf prev := by
    rw [hFirstTel]
    simpa only [Int.cast_natCast] using hFirstRecurrence
  have hAnti := niveauTwoCarryEquation_antiPeriodic hp hf sigma sigma' J K
    hComplementary hK (pin.pinnedNiveauTwoCarry_spec J hComplementary hJ)
  let startHalf : ZMod (2 * f) := start + f
  let xHalf : Nat → Int := fun k ↦
    pin.pinnedNiveauTwoCarry J hComplementary hJ (startHalf + (k : Nat))
  have hStartHalf : xHalf 0 = 0 := by
    dsimp only [xHalf]
    rw [show startHalf + (0 : Nat) = start + (f : ZMod (2 * f)) by
      simp [startHalf]]
    rw [hAnti start, hStart]
    norm_num
  have hSourceZeroHalf : ∀ k, k ≤ length →
      sigma.periodicU hf (startHalf + (k + 1 : Nat)) = 0 := by
    intro k hk
    have hIndex : startHalf + (k + 1 : Nat) =
        start + (k + 1 : Nat) + f := by
      simp only [startHalf]
      push_cast
      ring
    rw [hIndex, PhantomWeight.periodicU, periodicIndex_add_half]
    simpa only [PhantomWeight.periodicU] using hSourceZero k hk
  have hInteriorHalf : ∀ k, k ≤ length →
      v (startHalf + (k + 1 : Nat)) =
        (p : Int) * xHalf k - xHalf (k + 1) := by
    intro k hk
    have hEquation := pin.niveauTwo_paCarryEquation J hComplementary hJ
      (startHalf + (k + 1 : Nat)) (hSourceZeroHalf k hk)
    have hPred : startHalf + (k + 1 : Nat) - 1 =
        startHalf + (k : Nat) := by
      push_cast
      ring
    rw [hPred] at hEquation
    simpa only [v, K, hK, xHalf] using hEquation
  have hEndpointDouble : endpoint + (f : ZMod (2 * f)) + f = endpoint := by
    calc
      endpoint + f + f = endpoint + (2 * f : Nat) := by push_cast; ring
      _ = endpoint := by simp
  have hEndpointNotMem' : endpoint ∉ J := by
    simpa only [endpoint] using hEndpointNotMem
  have hEndpointHalfMem : endpoint + (f : ZMod (2 * f)) ∈ J := by
    apply (hComplementary (endpoint + (f : ZMod (2 * f)))).2
    rw [hEndpointDouble]
    exact hEndpointNotMem'
  have hEndpointHalfEquation : v (endpoint + (f : ZMod (2 * f))) =
      -(sigma.periodicU hf endpoint : Int) +
          (p : Int) * xHalf (length + 1) - xHalf (length + 2) := by
    have hSourceSign :
        (Profile.niveauTwo J hComplementary).sign
            (endpoint + (f : ZMod (2 * f))) = (-1 : Int) := by
      simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set,
        hEndpointHalfMem]
    have hRaw := pin.pinnedNiveauTwoCarry_spec J hComplementary hJ
      (endpoint + (f : ZMod (2 * f)))
    have hPred : endpoint + (f : ZMod (2 * f)) - 1 =
        startHalf + (length + 1 : Nat) := by
      simp only [endpoint, startHalf]
      push_cast
      ring
    have hPeriodicSource : sigma.periodicU hf
        (endpoint + (f : ZMod (2 * f))) =
        sigma.periodicU hf endpoint := by
      simp only [PhantomWeight.periodicU, periodicIndex_add_half]
    simp only [niveauTwoCarryInput] at hRaw
    rw [hSourceSign, hPeriodicSource, hPred] at hRaw
    norm_num at hRaw
    have hRaw' :
        v (endpoint + (f : ZMod (2 * f))) +
            (sigma.periodicU hf endpoint : Int) =
          (p : Int) * xHalf (length + 1) - xHalf (length + 2) := by
      dsimp only [v, xHalf]
      rw [show startHalf + (length + 2 : Nat) =
        endpoint + (f : ZMod (2 * f)) by
          simp only [startHalf, endpoint]
          push_cast
          ring]
      convert hRaw using 1
      all_goals simp only [Nat.cast_add, Nat.cast_one]
    linear_combination hRaw'
  have hStartHalfEndpoint : startHalf + (length + 2 : Nat) =
      endpoint + (f : ZMod (2 * f)) := by
    simp only [startHalf, endpoint]
    push_cast
    ring
  have hHalfTel := naSignedIntervalWeightedSum_withEndpoint
    (by omega : 1 ≤ p) (by omega : 2 ≤ 2 * f) startHalf xHalf v
      (-(sigma.periodicU hf endpoint : Int))
      (by omega : length + 2 < 2 * f) hInteriorHalf
      (by rw [hStartHalfEndpoint]; exact hEndpointHalfEquation) hStartHalf
  have hEndHalf : xHalf (length + 2) = -x (length + 2) := by
    dsimp only [xHalf, x]
    rw [hStartHalfEndpoint, hAnti endpoint]
  have hHalfCoefficient :
      -(sigma.periodicU hf endpoint : Int) - xHalf (length + 2) =
        -(p : Int) := by
    rw [hEndHalf]
    linear_combination -hEndpoint'
  rw [hHalfCoefficient] at hHalfTel
  rw [hStartHalfEndpoint] at hHalfTel
  have hHalfRecurrence := niveauTwoFundamentalExponent_succ p f
    (by omega : 1 ≤ p) hf (prev + f)
  have hHalfSucc : prev + f + 1 = endpoint + f := by
    calc
      prev + f + 1 = prev + 1 + f := by ring
      _ = endpoint + f := by rw [hPrevSucc]
  rw [hHalfSucc] at hHalfRecurrence
  have hHalfRecurrence' :
      (p : ZMod (p ^ (2 * f) - 1)) *
          inversePower p (2 * f) (by omega) (endpoint + f) =
        inversePower p (2 * f) (by omega) (prev + f) := by
    simpa only [niveauTwoFundamentalExponent] using hHalfRecurrence
  have hHalf :
      translationExponent p (2 * f) (by omega) (fun i ↦
          (↑(paCyclicInterval startHalf (length + 1)) :
            Set (ZMod (2 * f))).indicator (fun _ ↦ (1 : Int)) i * v i) =
        -niveauTwoFundamentalExponent p f hf (prev + f) := by
    rw [hHalfTel]
    norm_num only [Int.cast_neg, Int.cast_natCast]
    rw [neg_mul, hHalfRecurrence']
    simp only [niveauTwoFundamentalExponent]
  let T : Set (ZMod (2 * f)) := ↑(paCyclicInterval start (length + 1))
  let Tf : Set (ZMod (2 * f)) := ↑(paCyclicInterval startHalf (length + 1))
  have hPeriodic : periodicIndexSet hf
        (↑(paCyclicInterval (periodicIndex hf start) (length + 1)) :
          Set (ZMod f)) = T ∪ Tf := by
    simpa only [T, Tf, startHalf] using
      periodicIndexSet_paCyclicInterval hf start
  have hDisjoint : Disjoint T Tf := by
    simpa only [T, Tf, startHalf] using
      paCyclicInterval_disjoint_add_half start hLength
  have hfun :
      (fun i : ZMod (2 * f) ↦
        ((T ∪ Tf).indicator (fun _ ↦ (1 : Int)) i) * v i) =
      (fun i : ZMod (2 * f) ↦
        T.indicator (fun _ ↦ (1 : Int)) i * v i) +
      (fun i : ZMod (2 * f) ↦
        Tf.indicator (fun _ ↦ (1 : Int)) i * v i) := by
    funext i
    by_cases hiT : i ∈ T
    · have hiTf : i ∉ Tf := fun hi ↦ Set.disjoint_left.mp hDisjoint hiT hi
      simp [Set.indicator, hiT, hiTf]
    · by_cases hiTf : i ∈ Tf <;> simp [Set.indicator, hiT, hiTf]
  have hGoalFun :
      (fun i : ZMod (2 * f) ↦
        (periodicIndexSet hf
            (↑(paCyclicInterval (periodicIndex hf start) (length + 1)) :
              Set (ZMod f))).indicator (fun _ ↦ (1 : Int)) i *
          (Profile.niveauTwo
              (pin.niveauTwoTarget J hComplementary hJ)
              (pin.niveauTwoTarget_complementary J hComplementary hJ)).sign i *
            (sigma'.periodicU hf i : Int)) =
      (fun i : ZMod (2 * f) ↦
        (periodicIndexSet hf
            (↑(paCyclicInterval (periodicIndex hf start) (length + 1)) :
              Set (ZMod f))).indicator (fun _ ↦ (1 : Int)) i * v i) := by
    funext i
    simp only [v, K, mul_assoc]
  rw [hGoalFun]
  rw [hPeriodic, hfun, translationExponent_add]
  change _ = _ at hFirst hHalf ⊢
  rw [hFirst, hHalf]
  simp only [prev]
  ring

/-- The same no-wrap argument for a complementary niveau-two profile.  If
the endpoint is the half-period translate of the start, anti-periodicity
makes its carry zero and again contradicts the strict endpoint bound. -/
theorem niveauTwo_naEndpointP_length_lt_period
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (start : ZMod (2 * f)) (hPrefix : length + 1 < f)
    (huStrict : sigma.periodicU hf (start + (length + 2 : Nat)) < p)
    (hStart : pin.pinnedNiveauTwoCarry J hComplementary hJ start = 0)
    (hEndpoint :
      (sigma.periodicU hf (start + (length + 2 : Nat)) : Int) -
          pin.pinnedNiveauTwoCarry J hComplementary hJ
            (start + (length + 2 : Nat)) = p) :
    length + 2 < f := by
  by_contra hNotLength
  have hLengthEq : length + 2 = f := by omega
  let K : Set (ZMod (2 * f)) := pin.niveauTwoTarget J hComplementary hJ
  let hK : ∀ i, i ∈ K ↔ i + f ∉ K :=
    pin.niveauTwoTarget_complementary J hComplementary hJ
  have hAnti := niveauTwoCarryEquation_antiPeriodic hp hf sigma sigma' J K
    hComplementary hK (pin.pinnedNiveauTwoCarry_spec J hComplementary hJ)
  have hIndex : start + (length + 2 : Nat) = start + f := by
    rw [hLengthEq]
  have hEndpoint' := hEndpoint
  rw [hIndex, hAnti start, hStart] at hEndpoint'
  norm_num at hEndpoint'
  have huStrict' :
      (sigma.periodicU hf (start + (length + 2 : Nat)) : Int) < p := by
    exact_mod_cast huStrict
  rw [hIndex] at huStrict'
  omega

/-- The raw endpoint alternative supplied by `lem:alt` in case (N.a)
strengthens to the displayed alternative `eq:Na-eq`: the homogeneous
difference recurrence forces both bounded paired differences to vanish. -/
-- KLSposet.Pinning.naEndpointAlternative formalizes \label{eq:Na-eq} in poset.tex.
theorem naEndpointAlternative {p : Nat} (hp3 : 3 ≤ p)
    {u sPrev sNext dPrev dNext : Int}
    (hdPrev : |dPrev| ≤ 2) (hdNext : |dNext| ≤ 2)
    (hAlternative :
      -u = (p : Int) * sPrev - sNext ∨
        (p : Int) * dPrev = dNext) :
    (-u = (p : Int) * sPrev - sNext) ∨
      (dPrev = 0 ∧ dNext = 0) := by
  rcases hAlternative with hSum | hDifference
  · exact Or.inl hSum
  · right
    rcases abs_le.mp hdPrev with ⟨hdPrevLower, hdPrevUpper⟩
    rcases abs_le.mp hdNext with ⟨hdNextLower, hdNextUpper⟩
    interval_cases dPrev <;> norm_num at hDifference ⊢ <;> omega

/-- The displayed case-(N.a) endpoint alternative for an actual compatible
niveau-one profile omitting the endpoint coordinate.  The normalized pinned
alternative supplies the raw disjunction, while nonexceptionality supplies
the sharp paired-difference bounds that make the homogeneous branch zero. -/
-- KLSposet.Pinning.niveauOne_naEndpointAlternative_of_pinnedCarries formalizes \label{eq:Na-eq} in poset.tex.
theorem niveauOne_naEndpointAlternative_of_pinnedCarries
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈
      compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod f) (hi : i ∉ J) :
    (-(sigma.u i : Int) =
        (p : Int) * pin.pairedCarrySum hEmpty (.niveauOne J) hJ (i - 1) -
          pin.pairedCarrySum hEmpty (.niveauOne J) hJ i) ∨
      (pin.pairedCarryDifference hEmpty (.niveauOne J) hJ (i - 1) = 0 ∧
        pin.pairedCarryDifference hEmpty (.niveauOne J) hJ i = 0) := by
  have hBounds :=
    (pin.pairedCarry_bounds_or_exception hp3 hEmpty (.niveauOne J) hJ).resolve_right
      hNotExceptional
  exact naEndpointAlternative hp3 (hBounds.2 (i - 1)) (hBounds.2 i)
    ((pin.niveauOnePairedCarryAlternative_normalized hEmpty J hJ i).2 hi)

/-- The same concrete endpoint alternative for a complementary niveau-two
profile on the doubled index set. -/
-- KLSposet.Pinning.niveauTwo_naEndpointAlternative_of_pinnedCarries formalizes \label{eq:Na-eq} in poset.tex.
theorem niveauTwo_naEndpointAlternative_of_pinnedCarries
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod (2 * f)) (hi : i ∉ J) :
    (-(sigma.periodicU hf i : Int) =
        (p : Int) * pin.pairedCarrySum hEmpty
            (.niveauTwo J hComplementary) hJ (i - 1) -
          pin.pairedCarrySum hEmpty (.niveauTwo J hComplementary) hJ i) ∨
      (pin.pairedCarryDifference hEmpty (.niveauTwo J hComplementary) hJ
            (i - 1) = 0 ∧
        pin.pairedCarryDifference hEmpty (.niveauTwo J hComplementary) hJ
            i = 0) := by
  have hBounds :=
    (pin.pairedCarry_bounds_or_exception hp3 hEmpty
      (.niveauTwo J hComplementary) hJ).resolve_right hNotExceptional
  exact naEndpointAlternative hp3 (hBounds.2 (i - 1)) (hBounds.2 i)
    ((pin.niveauTwoPairedCarryAlternative_normalized hEmpty J hComplementary
      hJ i).2 hi)

/-- The niveau-one instance of the case-(N.a) bridge: when the profile selects
both modified coordinates, toggling the successor in the source profile and
then adding the inverse power at `j` gives the left exponent after `nu_j`. -/
-- KLSposet.Pinning.niveauOne_naExponentBridge formalizes \label{eq:Na-bridge} in poset.tex.
theorem niveauOne_naExponentBridge {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (j : ZMod f) (valid : sigma.NuValid j)
    (J : Set (ZMod f)) (hj : j ∈ J) (hj1 : j + 1 ∈ J) :
    (sigma.nu hp hf j valid).t +
        niveauOneProfileSum hf (sigma.nu hp hf j valid) J =
      sigma.t + niveauOneProfileSum hf sigma (symmDiff J {j + 1}) +
        inversePower p f hf j := by
  have hsucc : j + 1 ≠ j := by
    intro h
    have hone : (1 : ZMod f) ≠ 0 := by
      rw [Ne, ZMod.one_eq_zero_iff]
      omega
    apply hone
    calc
      (1 : ZMod f) = (j + 1) - j := by ring
      _ = 0 := by rw [h]; simp
  let u1 := sigma.u (j + 1)
  have hsumNu :
      niveauOneProfileSum hf (sigma.nu hp hf j valid) J =
        niveauOneProfileSum hf sigma J + 2 * inversePower p f hf j -
          2 * (u1 : ZMod (p ^ f - 1)) * inversePower p f hf (j + 1) := by
    rw [← translationExponent_niveauOne_indicator,
      ← translationExponent_niveauOne_indicator]
    have hfun :
        (fun i : ZMod f ↦ ((Profile.niveauOne J).indicator i : Int) *
          (((sigma.nu hp hf j valid).u i : Nat) : Int)) =
        (fun i : ZMod f ↦ ((Profile.niveauOne J).indicator i : Int) *
          (sigma.u i : Int)) +
        (fun i : ZMod f ↦ if i = j then 1 else 0) +
        (fun i : ZMod f ↦
          if i = j + 1 then (p : Int) - 2 * (u1 : Int) else 0) := by
      funext i
      by_cases hij : i = j
      · subst i
        simp [PhantomWeight.nu, Profile.indicator, Profile.Contains,
          Profile.set, hj, Ne.symm hsucc]
      · by_cases hij1 : i = j + 1
        · subst i
          have hu1le : u1 ≤ p := sigma.u_le _
          simp only [PhantomWeight.nu, hsucc, if_false, if_pos, Pi.add_apply]
          rw [Nat.cast_sub hu1le]
          simp [Profile.indicator, Profile.Contains, Profile.set, hj1, u1]
          ring
        · simp [PhantomWeight.nu, Profile.indicator, Profile.Contains,
            Profile.set, hij, hij1]
    rw [hfun, translationExponent_add, translationExponent_add,
      PhantomWeight.translationExponent_single,
      PhantomWeight.translationExponent_single]
    norm_num only [Int.cast_one, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [sub_mul, inversePower_succ p f hp hf j]
    ring
  have hsumToggle :
      niveauOneProfileSum hf sigma (symmDiff J {j + 1}) =
        niveauOneProfileSum hf sigma J -
          (u1 : ZMod (p ^ f - 1)) * inversePower p f hf (j + 1) := by
    rw [← translationExponent_niveauOne_indicator,
      ← translationExponent_niveauOne_indicator]
    have hfun :
        (fun i : ZMod f ↦
          ((Profile.niveauOne (symmDiff J {j + 1})).indicator i : Int) *
            (sigma.u i : Int)) =
        (fun i : ZMod f ↦ ((Profile.niveauOne J).indicator i : Int) *
          (sigma.u i : Int)) +
        (fun i : ZMod f ↦
          if i = j + 1 then -(u1 : Int) else 0) := by
      funext i
      by_cases hi : i = j + 1
      · subst i
        simp [Profile.indicator, Profile.Contains, Profile.set,
          Set.mem_symmDiff, hj1, u1]
      · have hiff : i ∈ symmDiff J {j + 1} ↔ i ∈ J := by
          simp [Set.mem_symmDiff, hi]
        simp only [Profile.indicator, Profile.Contains, Profile.set]
        by_cases hiJ : i ∈ J
        · have hiSymm := hiff.mpr hiJ
          simp [hiJ, hiSymm, hi]
        · have hiSymm : i ∉ symmDiff J {j + 1} := fun h ↦ hiJ (hiff.mp h)
          simp [hiJ, hiSymm, hi]
    rw [hfun, translationExponent_add,
      PhantomWeight.translationExponent_single]
    norm_num only [Int.cast_neg, Int.cast_natCast]
    ring
  rw [show (sigma.nu hp hf j valid).t =
      sigma.t - inversePower p f hf j +
        (u1 : ZMod (p ^ f - 1)) * inversePower p f hf (j + 1) by rfl,
    hsumNu, hsumToggle]
  ring

/-- The niveau-two instance of the case-(N.a) bridge. The periodic successor
toggle removes the selected lift and inserts its half-period translate; the
remaining correction is the doubled exponent difference representing
`(1 - p^f) p^{-j}`. -/
-- KLSposet.Pinning.niveauTwo_naExponentBridge formalizes \label{eq:Na-bridge} in poset.tex.
theorem niveauTwo_naExponentBridge {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (a : ZMod (2 * f))
    (valid : sigma.NuValid (periodicIndex hf a))
    (J : Set (ZMod (2 * f))) (hJ : ∀ i, i ∈ J ↔ i + f ∉ J)
    (ha : a ∈ J) (ha1 : a + 1 ∈ J) :
    liftQPlusOne p f
          (sigma.nu (by omega) hf (periodicIndex hf a) valid).t +
        niveauTwoProfileSum hf
          (sigma.nu (by omega) hf (periodicIndex hf a) valid) J =
      liftQPlusOne p f sigma.t +
          niveauTwoProfileSum hf sigma (symmDiff J {a + 1, a + 1 + f}) +
        niveauTwoFundamentalExponent p f hf a -
          niveauTwoFundamentalExponent p f hf (a + f) := by
  have hperiodicSucc :
      periodicIndex hf (a + 1) = periodicIndex hf a + 1 := by
    rw [periodicIndex_eq_castHom, periodicIndex_eq_castHom, map_add, map_one]
  have hsucc : periodicIndex hf a + 1 ≠ periodicIndex hf a := by
    intro h
    have hone : (1 : ZMod f) ≠ 0 := by
      rw [Ne, ZMod.one_eq_zero_iff]
      omega
    apply hone
    calc
      (1 : ZMod f) = (periodicIndex hf a + 1) - periodicIndex hf a := by ring
      _ = 0 := by rw [h]; simp
  have hsuccDouble : a + 1 ≠ a := by
    intro h
    have hone : (1 : ZMod (2 * f)) ≠ 0 := by
      rw [Ne, ZMod.one_eq_zero_iff]
      omega
    apply hone
    calc
      (1 : ZMod (2 * f)) = (a + 1) - a := by ring
      _ = 0 := by rw [h]; simp
  have haHalf : a + f ∉ J := (hJ a).mp ha
  have ha1Half : a + 1 + f ∉ J := (hJ (a + 1)).mp ha1
  have hhalf : (f : ZMod (2 * f)) ≠ 0 := by
    intro hzero
    have hdiv : 2 * f ∣ f :=
      (ZMod.natCast_eq_zero_iff f (2 * f)).mp hzero
    have hle : 2 * f ≤ f := Nat.le_of_dvd (by omega) hdiv
    omega
  have hhalfSelf (i : ZMod (2 * f)) : i + f ≠ i := by
    intro h
    apply hhalf
    calc
      (f : ZMod (2 * f)) = (i + f) - i := by ring
      _ = 0 := by rw [h]; simp
  let u1 := sigma.u (periodicIndex hf (a + 1))
  have hsumNu :
      niveauTwoProfileSum hf
          (sigma.nu (by omega) hf (periodicIndex hf a) valid) J =
        niveauTwoProfileSum hf sigma J +
          2 * niveauTwoFundamentalExponent p f hf a -
          2 * (u1 : ZMod (p ^ (2 * f) - 1)) *
            niveauTwoFundamentalExponent p f hf (a + 1) := by
    rw [← translationExponent_niveauTwo_indicator hf
        (sigma.nu (by omega) hf (periodicIndex hf a) valid) J hJ,
      ← translationExponent_niveauTwo_indicator hf sigma J hJ]
    have hfun :
        (fun i : ZMod (2 * f) ↦
          ((Profile.niveauTwo J hJ).indicator i : Int) *
            (((sigma.nu (by omega) hf (periodicIndex hf a) valid).periodicU
              hf i : Nat) : Int)) =
        (fun i : ZMod (2 * f) ↦
          ((Profile.niveauTwo J hJ).indicator i : Int) *
            (sigma.periodicU hf i : Int)) +
        (fun i : ZMod (2 * f) ↦ if i = a then (1 : Int) else 0) +
        (fun i : ZMod (2 * f) ↦
          if i = a + 1 then (p : Int) - 2 * (u1 : Int) else 0) := by
      funext i
      by_cases hi : periodicIndex hf i = periodicIndex hf a
      · rcases (periodicIndex_eq_iff_eq_or_eq_add_half hf i a).mp hi with rfl | rfl
        · simp [PhantomWeight.periodicU, PhantomWeight.nu,
            Profile.indicator, Profile.Contains, Profile.set, ha,
            Ne.symm hsuccDouble]
        · have hne1 : a + f ≠ a + 1 := by
            intro h
            apply hsucc
            calc
              periodicIndex hf a + 1 = periodicIndex hf (a + 1) :=
                hperiodicSucc.symm
              _ = periodicIndex hf (a + f) := by rw [h]
              _ = periodicIndex hf a := periodicIndex_add_half hf a
          simp [Profile.indicator, Profile.Contains, Profile.set, haHalf,
            hhalfSelf, hne1]
      · by_cases hi1 : periodicIndex hf i = periodicIndex hf (a + 1)
        · rcases (periodicIndex_eq_iff_eq_or_eq_add_half hf i (a + 1)).mp hi1 with
            rfl | rfl
          · have hu1le : u1 ≤ p := sigma.u_le _
            simp only [PhantomWeight.periodicU, PhantomWeight.nu,
              hperiodicSucc, hsucc, if_false, if_pos, Pi.add_apply]
            rw [← hperiodicSucc]
            rw [Nat.cast_sub hu1le]
            simp [Profile.indicator, Profile.Contains, Profile.set, ha1,
              hsuccDouble, u1]
            ring
          · have hne0 : a + 1 + f ≠ a := by
              intro h
              apply hsucc
              calc
                periodicIndex hf a + 1 = periodicIndex hf (a + 1) :=
                  hperiodicSucc.symm
                _ = periodicIndex hf (a + 1 + f) :=
                  (periodicIndex_add_half hf (a + 1)).symm
                _ = periodicIndex hf a := by rw [h]
            have hne1 : a + 1 + f ≠ a + 1 := hhalfSelf (a + 1)
            simp [PhantomWeight.periodicU, PhantomWeight.nu,
              hi1, hperiodicSucc, hsucc, Profile.indicator,
              Profile.Contains, Profile.set, ha1Half, hne0, hne1]
        · have hia : i ≠ a := fun h ↦ hi (h ▸ rfl)
          have hia1 : i ≠ a + 1 := fun h ↦ hi1 (h ▸ rfl)
          have hi1' : periodicIndex hf i ≠ periodicIndex hf a + 1 := by
            rw [← hperiodicSucc]
            exact hi1
          simp [PhantomWeight.periodicU, PhantomWeight.nu, hi,
            hi1', hia, hia1]
    rw [hfun, translationExponent_add, translationExponent_add,
      PhantomWeight.translationExponent_single,
      PhantomWeight.translationExponent_single]
    norm_num only [Int.cast_one, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [sub_mul, inversePower_succ p (2 * f) (by omega) (by omega) a]
    simp only [niveauTwoFundamentalExponent]
    ring
  let T : Set (ZMod (2 * f)) := {a + 1, a + 1 + f}
  have htwice (i : ZMod (2 * f)) : i + f + f = i := by
    calc
      i + f + f = i + (2 * f : Nat) := by push_cast; ring
      _ = i := by simp
  have hTperiodic (i : ZMod (2 * f)) : i ∈ T ↔ i + f ∈ T := by
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inr rfl
      · left
        exact htwice (a + 1)
    · rintro (h | h)
      · right
        calc
          i = i + f + f := (htwice i).symm
          _ = a + 1 + f := by rw [h]
      · left
        exact add_right_cancel h
  have hJToggle : ∀ i, i ∈ symmDiff J T ↔ i + f ∉ symmDiff J T := by
    intro i
    simp only [Set.mem_symmDiff]
    have hJi := hJ i
    have hTi := hTperiodic i
    tauto
  have hsumToggle :
      niveauTwoProfileSum hf sigma (symmDiff J T) =
        niveauTwoProfileSum hf sigma J -
          (u1 : ZMod (p ^ (2 * f) - 1)) *
            niveauTwoFundamentalExponent p f hf (a + 1) +
          (u1 : ZMod (p ^ (2 * f) - 1)) *
            niveauTwoFundamentalExponent p f hf (a + 1 + f) := by
    rw [← translationExponent_niveauTwo_indicator hf sigma (symmDiff J T)
        hJToggle,
      ← translationExponent_niveauTwo_indicator hf sigma J hJ]
    have hfun :
        (fun i : ZMod (2 * f) ↦
          ((Profile.niveauTwo (symmDiff J T) hJToggle).indicator i : Int) *
              (sigma.periodicU hf i : Int)) =
        (fun i : ZMod (2 * f) ↦
          ((Profile.niveauTwo J hJ).indicator i : Int) *
            (sigma.periodicU hf i : Int)) +
        (fun i : ZMod (2 * f) ↦ if i = a + 1 then -(u1 : Int) else 0) +
        (fun i : ZMod (2 * f) ↦
          if i = a + 1 + f then (u1 : Int) else 0) := by
      funext i
      by_cases hi : i = a + 1
      · subst i
        simp [Profile.indicator, Profile.Contains, Profile.set,
          Set.mem_symmDiff, T, ha1,
          Ne.symm (hhalfSelf (a + 1)), u1,
          PhantomWeight.periodicU]
      · by_cases hif : i = a + 1 + f
        · subst i
          simp [Profile.indicator, Profile.Contains, Profile.set,
            Set.mem_symmDiff, T, ha1Half, hi, u1,
            PhantomWeight.periodicU, periodicIndex_add_half]
        · have hiT : i ∉ T := by simp [T, hi, hif]
          have hiff : i ∈ symmDiff J T ↔ i ∈ J := by
            simp [Set.mem_symmDiff, hiT]
          simp only [Profile.indicator, Profile.Contains, Profile.set]
          by_cases hiJ : i ∈ J
          · have hiSymm := hiff.mpr hiJ
            simp [hiJ, hiSymm, hi, hif]
          · have hiSymm : i ∉ symmDiff J T := fun h ↦ hiJ (hiff.mp h)
            simp [hiJ, hiSymm, hi, hif]
    rw [hfun, translationExponent_add, translationExponent_add,
      PhantomWeight.translationExponent_single,
      PhantomWeight.translationExponent_single]
    norm_num only [Int.cast_natCast, Int.cast_neg]
    simp only [niveauTwoFundamentalExponent]
    ring
  rw [show
    (sigma.nu (by omega) hf (periodicIndex hf a) valid).t =
      sigma.t - inversePower p f hf (periodicIndex hf a) +
        (sigma.u (periodicIndex hf a + 1) : ZMod (p ^ f - 1)) *
          inversePower p f hf (periodicIndex hf a + 1) by rfl]
  dsimp [T] at hsumToggle
  rw [hsumNu, hsumToggle, liftQPlusOne_add hp hf,
    liftQPlusOne_sub hp hf, ← hperiodicSucc,
    liftQPlusOne_natCast_mul hp hf,
    ← niveauTwoFundamentalExponent_add_half_eq_lift hp hf a,
    ← niveauTwoFundamentalExponent_add_half_eq_lift hp hf (a + 1)]
  simp only [u1]
  ring

/-- If the first immediate case-(N.a) telescope ends in carry `-1`, toggling
that target interval supplies the required niveau-one exponent witness for
the `nu` operation. -/
theorem niveauOne_naTerminalNegOnePinnedProfileExponentWitness
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (start : ZMod f) (hLength : length + 1 < f)
    (valid : sigma.NuValid (start + (length + 1 : Nat)))
    (J : Set (ZMod f))
    (hJPrev : start + (length + 1 : Nat) ∈ J)
    (hJEndpoint : start + (length + 2 : Nat) ∈ J)
    (hJMinus : Profile.niveauOne
        (symmDiff J {start + (length + 2 : Nat)}) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hSourceZero : ∀ k, k ≤ length →
      sigma.u (start + (k + 1 : Nat)) = 0)
    (hStart : pin.pinnedNiveauOneCarry
      (symmDiff J {start + (length + 2 : Nat)}) hJMinus start = 0)
    (hEnd : pin.pinnedNiveauOneCarry
      (symmDiff J {start + (length + 2 : Nat)}) hJMinus
        (start + (length + 1 : Nat)) = -1) :
    ∃ K : Set (ZMod f),
      profileLeftExponent hf
          (sigma.nu (by omega) hf (start + (length + 1 : Nat)) valid)
          (.niveauOne J) =
      profileLeftExponent hf sigma' (.niveauOne K) := by
  classical
  letI : NeZero f := ⟨by omega⟩
  let prev : ZMod f := start + (length + 1 : Nat)
  let endpoint : ZMod f := start + (length + 2 : Nat)
  let JMinus : Set (ZMod f) := symmDiff J {endpoint}
  let K : Set (ZMod f) := pin.niveauOneTarget JMinus hJMinus
  let T : Set (ZMod f) := ↑(paCyclicInterval start length)
  have hPair : profileCharacterPair hp hf chars sigma (.niveauOne JMinus) =
      profileCharacterPair hp hf chars sigma' (.niveauOne K) := by
    rw [← pin.niveauOneTarget_spec JMinus hJMinus]
    exact pin.target_pair_eq (.niveauOne JMinus) hJMinus
  have hCongr := niveauOneProfileSum_congr_left_of_pair_eq hp hf chars
    sigma sigma' JMinus K hPair
  have hSigned :=
    pin.niveauOne_naTerminalNegOneSignedIntervalWeightedSum JMinus hJMinus
      start hLength hSourceZero hStart hEnd
  have hToggle := niveauOneProfileSum_symmDiff_eq_add_signed hf sigma' K T
  have hfun :
      (fun i : ZMod f ↦
        ((Profile.niveauOne T).indicator i : Int) *
          (Profile.niveauOne K).sign i * (sigma'.u i : Int)) =
        (fun i : ZMod f ↦ T.indicator (fun _ ↦ (1 : Int)) i *
          ((Profile.niveauOne K).sign i * (sigma'.u i : Int))) := by
    funext i
    by_cases hi : i ∈ T <;>
      simp [Profile.indicator, Profile.Contains, Profile.set, Set.indicator,
        hi]
  rw [hfun, hSigned] at hToggle
  have hSucc : prev + 1 = endpoint := by
    simp only [prev, endpoint]
    push_cast
    ring
  have hBridge := niveauOne_naExponentBridge (by omega : 1 ≤ p) hf sigma
    prev valid J (by simpa only [prev] using hJPrev)
      (by rw [hSucc]; simpa only [endpoint] using hJEndpoint)
  rw [hSucc] at hBridge
  refine ⟨symmDiff K T, ?_⟩
  simp only [profileLeftExponent, CharacterExponent.niveauOne.injEq]
  change (sigma.nu (by omega) hf prev valid).t +
      niveauOneProfileSum hf (sigma.nu (by omega) hf prev valid) J =
    sigma'.t + niveauOneProfileSum hf sigma' (symmDiff K T)
  rw [hBridge, hToggle]
  linear_combination hCongr

/-- The same terminal-`-1` immediate exponent witness for a complementary
niveau-two source profile and the periodic target interval toggle. -/
theorem niveauTwo_naTerminalNegOnePinnedProfileExponentWitness
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (start : ZMod (2 * f)) (hLength : length + 1 < f)
    (valid : sigma.NuValid
      (periodicIndex hf (start + (length + 1 : Nat))))
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJPrev : start + (length + 1 : Nat) ∈ J)
    (hJEndpoint : start + (length + 2 : Nat) ∈ J)
    (hMinusComplementary : ∀ i,
      i ∈ symmDiff J
          {start + (length + 2 : Nat), start + (length + 2 : Nat) + f} ↔
        i + f ∉ symmDiff J
          {start + (length + 2 : Nat), start + (length + 2 : Nat) + f})
    (hJMinus : Profile.niveauTwo
        (symmDiff J
          {start + (length + 2 : Nat), start + (length + 2 : Nat) + f})
        hMinusComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hSourceZero : ∀ k, k ≤ length →
      sigma.periodicU hf (start + (k + 1 : Nat)) = 0)
    (hStart : pin.pinnedNiveauTwoCarry
      (symmDiff J
        {start + (length + 2 : Nat), start + (length + 2 : Nat) + f})
      hMinusComplementary hJMinus start = 0)
    (hEnd : pin.pinnedNiveauTwoCarry
      (symmDiff J
        {start + (length + 2 : Nat), start + (length + 2 : Nat) + f})
      hMinusComplementary hJMinus (start + (length + 1 : Nat)) = -1) :
    ∃ (K : Set (ZMod (2 * f))) (hK : ∀ i, i ∈ K ↔ i + f ∉ K),
      profileLeftExponent hf
          (sigma.nu (by omega) hf
            (periodicIndex hf (start + (length + 1 : Nat))) valid)
          (.niveauTwo J hComplementary) =
        profileLeftExponent hf sigma' (.niveauTwo K hK) := by
  classical
  let prev : ZMod (2 * f) := start + (length + 1 : Nat)
  let endpoint : ZMod (2 * f) := start + (length + 2 : Nat)
  let JMinus : Set (ZMod (2 * f)) := symmDiff J {endpoint, endpoint + f}
  let K : Set (ZMod (2 * f)) :=
    pin.niveauTwoTarget JMinus hMinusComplementary hJMinus
  let hK : ∀ i, i ∈ K ↔ i + f ∉ K :=
    pin.niveauTwoTarget_complementary JMinus hMinusComplementary hJMinus
  let T : Set (ZMod (2 * f)) := periodicIndexSet hf
    (↑(paCyclicInterval (periodicIndex hf start) length) : Set (ZMod f))
  let L : Set (ZMod (2 * f)) := symmDiff K T
  have hTPeriodic (i : ZMod (2 * f)) : i ∈ T ↔ i + f ∈ T := by
    simp [T, periodicIndexSet, periodicIndex_add_half]
  have hL : ∀ i, i ∈ L ↔ i + f ∉ L := by
    intro i
    simp only [L, Set.mem_symmDiff]
    have hKi := hK i
    have hTi := hTPeriodic i
    tauto
  have hPair :
      profileCharacterPair hp hf chars sigma
          (.niveauTwo JMinus hMinusComplementary) =
        profileCharacterPair hp hf chars sigma' (.niveauTwo K hK) := by
    rw [← pin.niveauTwoTarget_spec JMinus hMinusComplementary hJMinus]
    exact pin.target_pair_eq (.niveauTwo JMinus hMinusComplementary) hJMinus
  have hCongr := niveauTwoProfileSum_congr_left_of_pair_eq hp hf chars
    sigma sigma' JMinus K hMinusComplementary hK hPair
  have hSigned :=
    pin.niveauTwo_naTerminalNegOneSignedPeriodicIntervalWeightedSum JMinus
      hMinusComplementary hJMinus start hLength hSourceZero hStart hEnd
  have hToggle := niveauTwoProfileSum_symmDiff_eq_add_signed hf sigma' K T hK
  rw [hSigned] at hToggle
  change niveauTwoProfileSum hf sigma' L = _ at hToggle
  have hSucc : prev + 1 = endpoint := by
    simp only [prev, endpoint]
    push_cast
    ring
  have hBridge := niveauTwo_naExponentBridge (by omega : 2 ≤ p) hf sigma
    prev valid J hComplementary (by simpa only [prev] using hJPrev)
      (by rw [hSucc]; simpa only [endpoint] using hJEndpoint)
  rw [hSucc] at hBridge
  refine ⟨L, hL, ?_⟩
  simp only [profileLeftExponent, CharacterExponent.niveauTwo.injEq]
  change liftQPlusOne p f
        (sigma.nu (by omega) hf (periodicIndex hf prev) valid).t +
      niveauTwoProfileSum hf
        (sigma.nu (by omega) hf (periodicIndex hf prev) valid) J =
    liftQPlusOne p f sigma'.t + niveauTwoProfileSum hf sigma' L
  rw [hBridge, hToggle]
  linear_combination hCongr

/-- The second immediate case-(N.a) niveau-one witness toggles the interval
through the first positive source coordinate.  The endpoint equation
`u - x = p` makes its signed contribution equal the correction in
`eq:Na-bridge`. -/
theorem niveauOne_naEndpointPPinnedProfileExponentWitness
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (start : ZMod f) (hLength : length + 1 < f)
    (valid : sigma.NuValid (start + (length + 1 : Nat)))
    (J : Set (ZMod f))
    (hJPrev : start + (length + 1 : Nat) ∈ J)
    (hJEndpoint : start + (length + 2 : Nat) ∈ J)
    (hJMinus : Profile.niveauOne
        (symmDiff J {start + (length + 2 : Nat)}) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hJMinusEndpoint : start + (length + 2 : Nat) ∉
      symmDiff J {start + (length + 2 : Nat)})
    (huEndpointStrict : sigma.u (start + (length + 2 : Nat)) < p)
    (hSourceZero : ∀ k, k ≤ length →
      sigma.u (start + (k + 1 : Nat)) = 0)
    (hStart : pin.pinnedNiveauOneCarry
      (symmDiff J {start + (length + 2 : Nat)}) hJMinus start = 0)
    (hEndpoint :
      (sigma.u (start + (length + 2 : Nat)) : Int) -
          pin.pinnedNiveauOneCarry
            (symmDiff J {start + (length + 2 : Nat)}) hJMinus
            (start + (length + 2 : Nat)) = p) :
    ∃ K : Set (ZMod f),
      profileLeftExponent hf
          (sigma.nu (by omega) hf (start + (length + 1 : Nat)) valid)
          (.niveauOne J) =
        profileLeftExponent hf sigma' (.niveauOne K) := by
  classical
  let prev : ZMod f := start + (length + 1 : Nat)
  let endpoint : ZMod f := start + (length + 2 : Nat)
  let JMinus : Set (ZMod f) := symmDiff J {endpoint}
  let K : Set (ZMod f) := pin.niveauOneTarget JMinus hJMinus
  let T : Set (ZMod f) := ↑(paCyclicInterval start (length + 1))
  have hPair : profileCharacterPair hp hf chars sigma (.niveauOne JMinus) =
      profileCharacterPair hp hf chars sigma' (.niveauOne K) := by
    rw [← pin.niveauOneTarget_spec JMinus hJMinus]
    exact pin.target_pair_eq (.niveauOne JMinus) hJMinus
  have hCongr := niveauOneProfileSum_congr_left_of_pair_eq hp hf chars
    sigma sigma' JMinus K hPair
  have hEndpointLength : length + 2 < f :=
    naEndpointP_length_lt_period start sigma.u
      (pin.pinnedNiveauOneCarry JMinus hJMinus) hLength huEndpointStrict
      (by simpa only [JMinus, endpoint] using hStart)
      (by simpa only [JMinus, endpoint] using hEndpoint)
  have hSigned :=
    pin.niveauOne_naEndpointPSignedIntervalWeightedSum JMinus hJMinus start
      hEndpointLength (by simpa only [JMinus, endpoint] using hJMinusEndpoint)
      hSourceZero (by simpa only [JMinus, endpoint] using hStart)
      (by simpa only [JMinus, endpoint] using hEndpoint)
  have hToggle := niveauOneProfileSum_symmDiff_eq_add_signed hf sigma' K T
  have hfun :
      (fun i : ZMod f ↦
        ((Profile.niveauOne T).indicator i : Int) *
          (Profile.niveauOne K).sign i * (sigma'.u i : Int)) =
        (fun i : ZMod f ↦ T.indicator (fun _ ↦ (1 : Int)) i *
          ((Profile.niveauOne K).sign i * (sigma'.u i : Int))) := by
    funext i
    by_cases hi : i ∈ T <;>
      simp [Profile.indicator, Profile.Contains, Profile.set, Set.indicator,
        hi]
  rw [hfun, hSigned] at hToggle
  have hSucc : prev + 1 = endpoint := by
    simp only [prev, endpoint]
    push_cast
    ring
  have hBridge := niveauOne_naExponentBridge (by omega : 1 ≤ p) hf sigma
    prev valid J (by simpa only [prev] using hJPrev)
      (by rw [hSucc]; simpa only [endpoint] using hJEndpoint)
  rw [hSucc] at hBridge
  refine ⟨symmDiff K T, ?_⟩
  simp only [profileLeftExponent, CharacterExponent.niveauOne.injEq]
  change (sigma.nu (by omega) hf prev valid).t +
      niveauOneProfileSum hf (sigma.nu (by omega) hf prev valid) J =
    sigma'.t + niveauOneProfileSum hf sigma' (symmDiff K T)
  rw [hBridge, hToggle]
  linear_combination hCongr

/-- The same endpoint-`p` immediate witness for a complementary niveau-two
profile, using the periodic interval through the first positive source
coordinate. -/
theorem niveauTwo_naEndpointPPinnedProfileExponentWitness
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (start : ZMod (2 * f)) (hLength : length + 1 < f)
    (valid : sigma.NuValid
      (periodicIndex hf (start + (length + 1 : Nat))))
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJPrev : start + (length + 1 : Nat) ∈ J)
    (hJEndpoint : start + (length + 2 : Nat) ∈ J)
    (hMinusComplementary : ∀ i,
      i ∈ symmDiff J
          {start + (length + 2 : Nat), start + (length + 2 : Nat) + f} ↔
        i + f ∉ symmDiff J
          {start + (length + 2 : Nat), start + (length + 2 : Nat) + f})
    (hJMinus : Profile.niveauTwo
        (symmDiff J
          {start + (length + 2 : Nat), start + (length + 2 : Nat) + f})
        hMinusComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hJMinusEndpoint : start + (length + 2 : Nat) ∉
      symmDiff J
        {start + (length + 2 : Nat), start + (length + 2 : Nat) + f})
    (huEndpointStrict :
      sigma.periodicU hf (start + (length + 2 : Nat)) < p)
    (hSourceZero : ∀ k, k ≤ length →
      sigma.periodicU hf (start + (k + 1 : Nat)) = 0)
    (hStart : pin.pinnedNiveauTwoCarry
      (symmDiff J
        {start + (length + 2 : Nat), start + (length + 2 : Nat) + f})
      hMinusComplementary hJMinus start = 0)
    (hEndpoint :
      (sigma.periodicU hf (start + (length + 2 : Nat)) : Int) -
          pin.pinnedNiveauTwoCarry
            (symmDiff J
              {start + (length + 2 : Nat), start + (length + 2 : Nat) + f})
            hMinusComplementary hJMinus
            (start + (length + 2 : Nat)) = p) :
    ∃ (K : Set (ZMod (2 * f))) (hK : ∀ i, i ∈ K ↔ i + f ∉ K),
      profileLeftExponent hf
          (sigma.nu (by omega) hf
            (periodicIndex hf (start + (length + 1 : Nat))) valid)
          (.niveauTwo J hComplementary) =
        profileLeftExponent hf sigma' (.niveauTwo K hK) := by
  classical
  let prev : ZMod (2 * f) := start + (length + 1 : Nat)
  let endpoint : ZMod (2 * f) := start + (length + 2 : Nat)
  let JMinus : Set (ZMod (2 * f)) := symmDiff J {endpoint, endpoint + f}
  let K : Set (ZMod (2 * f)) :=
    pin.niveauTwoTarget JMinus hMinusComplementary hJMinus
  let hK : ∀ i, i ∈ K ↔ i + f ∉ K :=
    pin.niveauTwoTarget_complementary JMinus hMinusComplementary hJMinus
  let T : Set (ZMod (2 * f)) := periodicIndexSet hf
    (↑(paCyclicInterval (periodicIndex hf start) (length + 1)) : Set (ZMod f))
  let L : Set (ZMod (2 * f)) := symmDiff K T
  have hTPeriodic (i : ZMod (2 * f)) : i ∈ T ↔ i + f ∈ T := by
    simp [T, periodicIndexSet, periodicIndex_add_half]
  have hL : ∀ i, i ∈ L ↔ i + f ∉ L := by
    intro i
    simp only [L, Set.mem_symmDiff]
    have hKi := hK i
    have hTi := hTPeriodic i
    tauto
  have hPair :
      profileCharacterPair hp hf chars sigma
          (.niveauTwo JMinus hMinusComplementary) =
        profileCharacterPair hp hf chars sigma' (.niveauTwo K hK) := by
    rw [← pin.niveauTwoTarget_spec JMinus hMinusComplementary hJMinus]
    exact pin.target_pair_eq (.niveauTwo JMinus hMinusComplementary) hJMinus
  have hCongr := niveauTwoProfileSum_congr_left_of_pair_eq hp hf chars
    sigma sigma' JMinus K hMinusComplementary hK hPair
  have hEndpointLength : length + 2 < f :=
    pin.niveauTwo_naEndpointP_length_lt_period JMinus hMinusComplementary
      hJMinus start hLength huEndpointStrict
      (by simpa only [JMinus, endpoint] using hStart)
      (by simpa only [JMinus, endpoint] using hEndpoint)
  have hSigned :=
    pin.niveauTwo_naEndpointPSignedPeriodicIntervalWeightedSum JMinus
      hMinusComplementary hJMinus start hEndpointLength
      (by simpa only [JMinus, endpoint] using hJMinusEndpoint)
      hSourceZero (by simpa only [JMinus, endpoint] using hStart)
      (by simpa only [JMinus, endpoint] using hEndpoint)
  have hToggle := niveauTwoProfileSum_symmDiff_eq_add_signed hf sigma' K T hK
  rw [hSigned] at hToggle
  change niveauTwoProfileSum hf sigma' L = _ at hToggle
  have hSucc : prev + 1 = endpoint := by
    simp only [prev, endpoint]
    push_cast
    ring
  have hBridge := niveauTwo_naExponentBridge (by omega : 2 ≤ p) hf sigma
    prev valid J hComplementary (by simpa only [prev] using hJPrev)
      (by rw [hSucc]; simpa only [endpoint] using hJEndpoint)
  rw [hSucc] at hBridge
  refine ⟨L, hL, ?_⟩
  simp only [profileLeftExponent, CharacterExponent.niveauTwo.injEq]
  change liftQPlusOne p f
        (sigma.nu (by omega) hf (periodicIndex hf prev) valid).t +
      niveauTwoProfileSum hf
        (sigma.nu (by omega) hf (periodicIndex hf prev) valid) J =
    liftQPlusOne p f sigma'.t + niveauTwoProfileSum hf sigma' L
  rw [hBridge, hToggle]
  linear_combination hCongr

/-- The homogeneous endpoint branch in case (N.a) is impossible.  Its first
carry equation forces the exceptional values `u = uTarget = p - 1` and
`xNext = -2`.  The auxiliary profile used in the manuscript then forces two
successive carries to be `-2`, after which the next carry equation contradicts
the sharp carry and coordinate bounds. -/
theorem naDifferenceEndpointBranch_impossible {p : Nat} (hp3 : 3 ≤ p)
    {u uTarget xNext epsilon : Int}
    (huUpper : u < p)
    (huTargetLower : 0 ≤ uTarget) (huTargetUpper : uTarget ≤ p)
    (hxNext : |xNext| ≤ 2) (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hEndpoint : epsilon * uTarget = -2 * (p : Int) + (u - xNext))
    (hNotEndpoint : u - xNext ≠ p)
    {xAuxPrev xAuxNext epsilonAux : Int}
    (hxAuxPrev : xAuxPrev = 2 ∨ xAuxPrev = -2)
    (hxAuxNext : |xAuxNext| ≤ 2)
    (hEpsilonAux : epsilonAux = 1 ∨ epsilonAux = -1)
    (hAuxiliary : (epsilonAux - 1) * ((p : Int) - 1) =
      (p : Int) * xAuxPrev - xAuxNext)
    {uNext uSourceNext xAfter epsilonNext : Int}
    (huNextLower : 0 ≤ uNext) (huNextUpper : uNext ≤ p)
    (huSourceNextLower : 0 ≤ uSourceNext)
    (hxAfter : |xAfter| ≤ 2)
    (hEpsilonNext : epsilonNext = 1 ∨ epsilonNext = -1)
    (hNext : epsilonNext * uNext + uSourceNext =
      (p : Int) * xAuxNext - xAfter) : False := by
  rcases abs_le.mp hxNext with ⟨hxNextLower, hxNextUpper⟩
  have hEndpointValues :
      u = (p : Int) - 1 ∧ uTarget = (p : Int) - 1 ∧
        xNext = -2 ∧ epsilon = -1 := by
    rcases hEpsilon with hEpsilon | hEpsilon <;> subst epsilon <;>
      norm_num at hEndpoint <;> omega
  rcases hEndpointValues with ⟨hu, huTarget, hxNextValue, hEpsilonValue⟩
  rcases abs_le.mp hxAuxNext with ⟨hxAuxNextLower, hxAuxNextUpper⟩
  have hAuxiliaryValues :
      xAuxPrev = -2 ∧ xAuxNext = -2 ∧ epsilonAux = -1 := by
    rcases hxAuxPrev with hxAuxPrev | hxAuxPrev <;> subst xAuxPrev <;>
      rcases hEpsilonAux with hEpsilonAux | hEpsilonAux <;>
      subst epsilonAux <;> norm_num at hAuxiliary <;> omega
  rcases hAuxiliaryValues with
    ⟨hxAuxPrevValue, hxAuxNextValue, hEpsilonAuxValue⟩
  rcases abs_le.mp hxAfter with ⟨hxAfterLower, hxAfterUpper⟩
  rw [hxAuxNextValue] at hNext
  rcases hEpsilonNext with hEpsilonNext | hEpsilonNext <;>
    subst epsilonNext <;> norm_num at hNext <;> omega

/-- The zero paired-difference branch at a concrete niveau-one case-(N.a)
endpoint is impossible.  The singleton auxiliary profile selecting the next
coordinate is compatible by support containment.  Its carry at the end of
the zero string is therefore `2` or `-2`; the endpoint and successor carry
equations instantiate `naDifferenceEndpointBranch_impossible`. -/
theorem niveauOne_naDifferenceEndpointBranch_impossible_of_pinnedCarries
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (start : ZMod f)
    (hBaseNonzero : ∀ k, 1 ≤ k → k ≤ length + 1 →
      pin.pinnedNiveauOneCarry ∅ hEmpty (start + (k : ZMod f)) ≠ 0)
    (hSourceZero : ∀ i, i ≤ length →
      sigma.u (start + ((i + 1 : Nat) : ZMod f)) = 0)
    (hBasePrev : pin.pinnedNiveauOneCarry ∅ hEmpty
      (start + ((length + 1 : Nat) : ZMod f)) = -2)
    (JMinus : Set (ZMod f))
    (hJMinus : Profile.niveauOne JMinus ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hJMinusEndpoint : start + ((length + 2 : Nat) : ZMod f) ∉ JMinus)
    (hDifference :
      pin.pairedCarryDifference hEmpty (.niveauOne JMinus) hJMinus
          (start + ((length + 1 : Nat) : ZMod f)) = 0 ∧
        pin.pairedCarryDifference hEmpty (.niveauOne JMinus) hJMinus
          (start + ((length + 2 : Nat) : ZMod f)) = 0)
    (huEndpointPositive : 0 < sigma.u
      (start + ((length + 2 : Nat) : ZMod f)))
    (huEndpointStrict : sigma.u
      (start + ((length + 2 : Nat) : ZMod f)) < p)
    (hNotEndpoint :
      (sigma.u (start + ((length + 2 : Nat) : ZMod f)) : Int) -
          pin.pinnedNiveauOneCarry JMinus hJMinus
            (start + ((length + 2 : Nat) : ZMod f)) ≠ p) : False := by
  classical
  let endpoint : ZMod f := start + ((length + 2 : Nat) : ZMod f)
  let prev : ZMod f := start + ((length + 1 : Nat) : ZMod f)
  have hPred : endpoint - 1 = prev := by
    simp only [endpoint, prev]
    push_cast
    ring
  have hBoundMinus : ∀ i,
      |pin.pinnedNiveauOneCarry JMinus hJMinus i| ≤ 2 :=
    (pin.pinnedNiveauOneCarry_bound_or_exception hp3 JMinus hJMinus).resolve_right
      hNotExceptional
  have hProfilePrev :
      pin.pinnedNiveauOneCarry JMinus hJMinus prev = -2 := by
    have hTwice := pin.two_mul_pairedCarryDifference hEmpty
      (.niveauOne JMinus) hJMinus prev
    have hDifferencePrev :
        pin.pairedCarryDifference hEmpty (.niveauOne JMinus) hJMinus prev = 0 := by
      simpa only [prev] using hDifference.1
    have hBasePrev' : pin.pinnedNiveauOneCarry ∅ hEmpty prev = -2 := by
      simpa only [prev] using hBasePrev
    simp only [sameNiveauCarry, baseCarryAt, hDifferencePrev, hBasePrev'] at hTwice
    omega
  let epsilon :=
    (Profile.niveauOne (pin.niveauOneTarget JMinus hJMinus)).sign endpoint
  have hEpsilon : epsilon = 1 ∨ epsilon = -1 := by
    by_cases hmem : endpoint ∈ pin.niveauOneTarget JMinus hJMinus
    · right
      simp [epsilon, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hmem]
    · left
      simp [epsilon, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hmem]
  have hSourceSign : (Profile.niveauOne JMinus).sign endpoint = 1 := by
    have hEndpointNotMem : endpoint ∉ JMinus := by
      simpa only [endpoint] using hJMinusEndpoint
    simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set,
      hEndpointNotMem]
  have hEndpointRaw := pin.pinnedNiveauOneCarry_spec JMinus hJMinus endpoint
  simp only [niveauOneCarryInput] at hEndpointRaw
  rw [hSourceSign, hPred, hProfilePrev] at hEndpointRaw
  norm_num at hEndpointRaw
  have hEndpoint :
      epsilon * (sigma'.u endpoint : Int) =
        -2 * (p : Int) +
          ((sigma.u endpoint : Int) -
            pin.pinnedNiveauOneCarry JMinus hJMinus endpoint) := by
    dsimp only [epsilon]
    linear_combination hEndpointRaw
  have hEndpointValues :
      (sigma.u endpoint : Int) = (p : Int) - 1 ∧
        (sigma'.u endpoint : Int) = (p : Int) - 1 ∧
        pin.pinnedNiveauOneCarry JMinus hJMinus endpoint = -2 ∧
        epsilon = -1 := by
    rcases abs_le.mp (hBoundMinus endpoint) with ⟨hLower, hUpper⟩
    have huPositive : (0 : Int) < sigma.u endpoint := by
      simpa only [endpoint] using (show
        (0 : Int) < sigma.u (start + ((length + 2 : Nat) : ZMod f)) by
          exact_mod_cast huEndpointPositive)
    have huUpper : (sigma.u endpoint : Int) < p := by
      simpa only [endpoint] using (show
        (sigma.u (start + ((length + 2 : Nat) : ZMod f)) : Int) < p by
          exact_mod_cast huEndpointStrict)
    have huTargetLower : (0 : Int) ≤ sigma'.u endpoint := by positivity
    have huTargetUpper : (sigma'.u endpoint : Int) ≤ p := by
      exact_mod_cast sigma'.u_le endpoint
    have hNotEndpoint' :
        (sigma.u endpoint : Int) -
            pin.pinnedNiveauOneCarry JMinus hJMinus endpoint ≠ p := by
      simpa only [endpoint] using hNotEndpoint
    rcases hEpsilon with hEpsilon | hEpsilon
    · rw [hEpsilon] at hEndpoint
      norm_num at hEndpoint
      exfalso
      omega
    · rw [hEpsilon] at hEndpoint
      norm_num at hEndpoint
      exact ⟨by omega, by omega, by omega, hEpsilon⟩
  let JAux : Set (ZMod f) := {endpoint + 1}
  have hSuccNe : endpoint + 1 ≠ endpoint := by
    intro hEq
    have hOne : (1 : ZMod f) ≠ 0 := by
      rw [Ne, ZMod.one_eq_zero_iff]
      omega
    apply hOne
    calc
      (1 : ZMod f) = (endpoint + 1) - endpoint := by ring
      _ = 0 := by rw [hEq]; simp
  have hAuxEndpoint : endpoint ∉ JAux := by
    simp only [JAux, Set.mem_singleton_iff]
    exact hSuccNe.symm
  have hAuxAfter : endpoint + 1 ∈ JAux := by simp [JAux]
  let hJAux : Profile.niveauOne JAux ∈
      compatibleProfiles hp hf chars sigma sigma' :=
    niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
      hsubset JAux
  have hAuxDichotomy :=
    pin.niveauOne_naPairedCarry_eq_or_eq_neg_on_zeroString hp3
      hNotExceptional hEmpty JAux hJAux start hBaseNonzero hSourceZero
  have hAuxPrev :
      pin.pinnedNiveauOneCarry JAux hJAux prev = 2 ∨
        pin.pinnedNiveauOneCarry JAux hJAux prev = -2 := by
    rcases hAuxDichotomy with hSame | hNegative
    · right
      calc
        pin.pinnedNiveauOneCarry JAux hJAux prev =
            pin.pinnedNiveauOneCarry ∅ hEmpty prev := by
          simpa only [prev] using hSame (length + 1) (by omega)
        _ = -2 := by simpa only [prev] using hBasePrev
    · left
      calc
        pin.pinnedNiveauOneCarry JAux hJAux prev =
            -pin.pinnedNiveauOneCarry ∅ hEmpty prev := by
          simpa only [prev] using hNegative (length + 1) (by omega)
        _ = 2 := by rw [show pin.pinnedNiveauOneCarry ∅ hEmpty prev = -2 by
          simpa only [prev] using hBasePrev]; norm_num
  have hBoundAux : ∀ i, |pin.pinnedNiveauOneCarry JAux hJAux i| ≤ 2 :=
    (pin.pinnedNiveauOneCarry_bound_or_exception hp3 JAux hJAux).resolve_right
      hNotExceptional
  let epsilonAux :=
    (Profile.niveauOne (pin.niveauOneTarget JAux hJAux)).sign endpoint
  have hEpsilonAux : epsilonAux = 1 ∨ epsilonAux = -1 := by
    by_cases hmem : endpoint ∈ pin.niveauOneTarget JAux hJAux
    · right
      simp [epsilonAux, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hmem]
    · left
      simp [epsilonAux, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hmem]
  have hAuxSourceSign : (Profile.niveauOne JAux).sign endpoint = 1 := by
    simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set,
      hAuxEndpoint]
  have hAuxRaw := pin.pinnedNiveauOneCarry_spec JAux hJAux endpoint
  simp only [niveauOneCarryInput] at hAuxRaw
  rw [hAuxSourceSign, hPred, hEndpointValues.1, hEndpointValues.2.1] at hAuxRaw
  have hAuxiliary :
      (epsilonAux - 1) * ((p : Int) - 1) =
        (p : Int) * pin.pinnedNiveauOneCarry JAux hJAux prev -
          pin.pinnedNiveauOneCarry JAux hJAux endpoint := by
    dsimp only [epsilonAux]
    linear_combination hAuxRaw
  let epsilonNext :=
    (Profile.niveauOne (pin.niveauOneTarget JAux hJAux)).sign (endpoint + 1)
  have hEpsilonNext : epsilonNext = 1 ∨ epsilonNext = -1 := by
    by_cases hmem : endpoint + 1 ∈ pin.niveauOneTarget JAux hJAux
    · right
      simp [epsilonNext, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hmem]
    · left
      simp [epsilonNext, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hmem]
  have hAuxSourceSignNext :
      (Profile.niveauOne JAux).sign (endpoint + 1) = -1 :=
    (Profile.sign_eq_neg_one_iff _ _).2 hAuxAfter
  have hAfterPred : endpoint + 1 - 1 = endpoint := by ring
  have hNextRaw := pin.pinnedNiveauOneCarry_spec JAux hJAux (endpoint + 1)
  simp only [niveauOneCarryInput] at hNextRaw
  rw [hAuxSourceSignNext, hAfterPred] at hNextRaw
  norm_num at hNextRaw
  have hNext :
      epsilonNext * (sigma'.u (endpoint + 1) : Int) +
          (sigma.u (endpoint + 1) : Int) =
        (p : Int) * pin.pinnedNiveauOneCarry JAux hJAux endpoint -
          pin.pinnedNiveauOneCarry JAux hJAux (endpoint + 1) := by
    dsimp only [epsilonNext]
    linear_combination hNextRaw
  apply naDifferenceEndpointBranch_impossible hp3
    (show (sigma.u endpoint : Int) < p by exact_mod_cast huEndpointStrict)
    (show (0 : Int) ≤ sigma'.u endpoint by positivity)
    (show (sigma'.u endpoint : Int) ≤ p by
      exact_mod_cast sigma'.u_le endpoint)
    (hBoundMinus endpoint) hEpsilon hEndpoint
    (by simpa only [endpoint] using hNotEndpoint)
    hAuxPrev (hBoundAux endpoint) hEpsilonAux hAuxiliary
    (show (0 : Int) ≤ sigma'.u (endpoint + 1) by positivity)
    (show (sigma'.u (endpoint + 1) : Int) ≤ p by
      exact_mod_cast sigma'.u_le (endpoint + 1))
    (show (0 : Int) ≤ sigma.u (endpoint + 1) by positivity)
    (hBoundAux (endpoint + 1)) hEpsilonNext hNext

/-- The zero paired-difference branch at a concrete niveau-two case-(N.a)
endpoint is impossible.  A shifted complementary profile selects the next
coordinate and omits the endpoint.  Support containment makes it compatible,
so the doubled zero-string dichotomy and its two carry equations instantiate
`naDifferenceEndpointBranch_impossible`. -/
theorem niveauTwo_naDifferenceEndpointBranch_impossible_of_pinnedCarries
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hNoncritical : sigma' ≠ PhantomWeight.critical p f sigma'.t)
    (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (start : ZMod (2 * f))
    (hBaseNonzero : ∀ k, 1 ≤ k → k ≤ length + 1 →
      pin.pinnedNiveauOneCarry ∅ hEmpty
        (periodicIndex hf (start + (k : ZMod (2 * f)))) ≠ 0)
    (hSourceZero : ∀ i, i ≤ length →
      sigma.periodicU hf
        (start + ((i + 1 : Nat) : ZMod (2 * f))) = 0)
    (hBasePrev : pin.pinnedNiveauOneCarry ∅ hEmpty
      (periodicIndex hf
        (start + ((length + 1 : Nat) : ZMod (2 * f)))) = -2)
    (JMinus : Set (ZMod (2 * f)))
    (hMinusComplementary : ∀ i, i ∈ JMinus ↔ i + f ∉ JMinus)
    (hJMinus : Profile.niveauTwo JMinus hMinusComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hJMinusEndpoint :
      start + ((length + 2 : Nat) : ZMod (2 * f)) ∉ JMinus)
    (hDifference :
      pin.pairedCarryDifference hEmpty
          (.niveauTwo JMinus hMinusComplementary) hJMinus
          (start + ((length + 1 : Nat) : ZMod (2 * f))) = 0 ∧
        pin.pairedCarryDifference hEmpty
          (.niveauTwo JMinus hMinusComplementary) hJMinus
          (start + ((length + 2 : Nat) : ZMod (2 * f))) = 0)
    (huEndpointPositive : 0 < sigma.periodicU hf
      (start + ((length + 2 : Nat) : ZMod (2 * f))))
    (huEndpointStrict : sigma.periodicU hf
      (start + ((length + 2 : Nat) : ZMod (2 * f))) < p)
    (hNotEndpoint :
      (sigma.periodicU hf
          (start + ((length + 2 : Nat) : ZMod (2 * f))) : Int) -
        pin.pinnedNiveauTwoCarry JMinus hMinusComplementary hJMinus
          (start + ((length + 2 : Nat) : ZMod (2 * f))) ≠ p) : False := by
  classical
  letI : NeZero f := ⟨by omega⟩
  letI : NeZero (2 * f) := ⟨by omega⟩
  letI : Fact (1 < 2 * f) := ⟨by omega⟩
  let endpoint : ZMod (2 * f) :=
    start + ((length + 2 : Nat) : ZMod (2 * f))
  let prev : ZMod (2 * f) :=
    start + ((length + 1 : Nat) : ZMod (2 * f))
  have hPred : endpoint - 1 = prev := by
    simp only [endpoint, prev]
    push_cast
    ring
  have hBoundMinus : ∀ i,
      |pin.pinnedNiveauTwoCarry JMinus hMinusComplementary hJMinus i| ≤ 2 :=
    pin.pinnedNiveauTwoCarry_abs_le_two hp3 JMinus hMinusComplementary hJMinus
  have hProfilePrev :
      pin.pinnedNiveauTwoCarry JMinus hMinusComplementary hJMinus prev = -2 := by
    have hTwice := pin.two_mul_pairedCarryDifference hEmpty
      (.niveauTwo JMinus hMinusComplementary) hJMinus prev
    have hDifferencePrev :
        pin.pairedCarryDifference hEmpty
            (.niveauTwo JMinus hMinusComplementary) hJMinus prev = 0 := by
      simpa only [prev] using hDifference.1
    have hBasePrev' : pin.pinnedNiveauOneCarry ∅ hEmpty
        (periodicIndex hf prev) = -2 := by
      simpa only [prev] using hBasePrev
    simp only [sameNiveauCarry, baseCarryAt, hDifferencePrev, hBasePrev'] at hTwice
    omega
  let epsilon :=
    (Profile.niveauTwo
      (pin.niveauTwoTarget JMinus hMinusComplementary hJMinus)
      (pin.niveauTwoTarget_complementary JMinus hMinusComplementary
        hJMinus)).sign endpoint
  have hEpsilon : epsilon = 1 ∨ epsilon = -1 := by
    by_cases hmem : endpoint ∈
        pin.niveauTwoTarget JMinus hMinusComplementary hJMinus
    · right
      simp [epsilon, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hmem]
    · left
      simp [epsilon, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hmem]
  have hSourceSign :
      (Profile.niveauTwo JMinus hMinusComplementary).sign endpoint = 1 := by
    have hEndpointNotMem : endpoint ∉ JMinus := by
      simpa only [endpoint] using hJMinusEndpoint
    simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set,
      hEndpointNotMem]
  have hEndpointRaw := pin.pinnedNiveauTwoCarry_spec JMinus
    hMinusComplementary hJMinus endpoint
  simp only [niveauTwoCarryInput] at hEndpointRaw
  rw [hSourceSign, hPred, hProfilePrev] at hEndpointRaw
  norm_num at hEndpointRaw
  have hEndpoint :
      epsilon * (sigma'.periodicU hf endpoint : Int) =
        -2 * (p : Int) +
          ((sigma.periodicU hf endpoint : Int) -
            pin.pinnedNiveauTwoCarry JMinus hMinusComplementary hJMinus
              endpoint) := by
    dsimp only [epsilon]
    linear_combination hEndpointRaw
  have hEndpointValues :
      (sigma.periodicU hf endpoint : Int) = (p : Int) - 1 ∧
        (sigma'.periodicU hf endpoint : Int) = (p : Int) - 1 ∧
        pin.pinnedNiveauTwoCarry JMinus hMinusComplementary hJMinus endpoint =
          -2 ∧ epsilon = -1 := by
    rcases abs_le.mp (hBoundMinus endpoint) with ⟨hLower, hUpper⟩
    have huPositive : (0 : Int) < sigma.periodicU hf endpoint := by
      simpa only [endpoint] using (show
        (0 : Int) < sigma.periodicU hf
            (start + ((length + 2 : Nat) : ZMod (2 * f))) by
          exact_mod_cast huEndpointPositive)
    have huUpper : (sigma.periodicU hf endpoint : Int) < p := by
      simpa only [endpoint] using (show
        (sigma.periodicU hf
            (start + ((length + 2 : Nat) : ZMod (2 * f))) : Int) < p by
          exact_mod_cast huEndpointStrict)
    have huTargetLower :
        (0 : Int) ≤ sigma'.periodicU hf endpoint := by positivity
    have huTargetUpper :
        (sigma'.periodicU hf endpoint : Int) ≤ p := by
      simp only [PhantomWeight.periodicU]
      exact_mod_cast sigma'.u_le (periodicIndex hf endpoint)
    have hNotEndpoint' :
        (sigma.periodicU hf endpoint : Int) -
            pin.pinnedNiveauTwoCarry JMinus hMinusComplementary hJMinus
              endpoint ≠ p := by
      simpa only [endpoint] using hNotEndpoint
    rcases hEpsilon with hEpsilon | hEpsilon
    · rw [hEpsilon] at hEndpoint
      norm_num at hEndpoint
      exfalso
      omega
    · rw [hEpsilon] at hEndpoint
      norm_num at hEndpoint
      exact ⟨by omega, by omega, by omega, hEpsilon⟩
  have hPeriodicSucc :
      periodicIndex hf (endpoint + 1) = periodicIndex hf endpoint + 1 := by
    rw [periodicIndex_eq_castHom, periodicIndex_eq_castHom, map_add, map_one]
  have hPeriodicSuccNe :
      periodicIndex hf (endpoint + 1) ≠ periodicIndex hf endpoint := by
    rw [hPeriodicSucc]
    intro hEq
    have hOne : (1 : ZMod f) ≠ 0 := by
      rw [Ne, ZMod.one_eq_zero_iff]
      omega
    apply hOne
    calc
      (1 : ZMod f) = (periodicIndex hf endpoint + 1) -
          periodicIndex hf endpoint := by ring
      _ = 0 := by rw [hEq]; simp
  let JAuxBase : Set (ZMod f) := {periodicIndex hf (endpoint + 1)}
  let JAux : Set (ZMod (2 * f)) :=
    shiftedNiveauTwoSet hf JAuxBase endpoint
  let hAuxComplementary : ∀ i, i ∈ JAux ↔ i + f ∉ JAux :=
    shiftedNiveauTwoSet_complementary hf JAuxBase endpoint
  have hAuxEndpoint : endpoint ∉ JAux := by
    have hHalf : (endpoint - endpoint).val < f := by simp; omega
    rw [show JAux = shiftedNiveauTwoSet hf JAuxBase endpoint from rfl,
      mem_shiftedNiveauTwoSet, if_pos hHalf]
    simp only [JAuxBase, Set.mem_singleton_iff]
    exact hPeriodicSuccNe.symm
  have hAuxAfter : endpoint + 1 ∈ JAux := by
    have hDiff : endpoint + 1 - endpoint = (1 : ZMod (2 * f)) := by ring
    have hHalf : (endpoint + 1 - endpoint).val < f := by
      rw [hDiff, ZMod.val_one]
      omega
    rw [show JAux = shiftedNiveauTwoSet hf JAuxBase endpoint from rfl,
      mem_shiftedNiveauTwoSet, if_pos hHalf]
    simp only [JAuxBase, Set.mem_singleton_iff]
  let hJAux : Profile.niveauTwo JAux hAuxComplementary ∈
      compatibleProfiles hp hf chars sigma sigma' :=
    mem_compatibleProfiles_of_subset_of_ne_critical hp3 hf chars sigma sigma'
      hsubset hNoncritical (.niveauTwo JAux hAuxComplementary)
  have hAuxDichotomy :=
    pin.niveauTwo_naPairedCarry_eq_or_eq_neg_on_zeroString hp3
      hNotExceptional hEmpty JAux hAuxComplementary hJAux start
      hBaseNonzero hSourceZero
  have hAuxPrev :
      pin.pinnedNiveauTwoCarry JAux hAuxComplementary hJAux prev = 2 ∨
        pin.pinnedNiveauTwoCarry JAux hAuxComplementary hJAux prev = -2 := by
    rcases hAuxDichotomy with hSame | hNegative
    · right
      calc
        pin.pinnedNiveauTwoCarry JAux hAuxComplementary hJAux prev =
            pin.pinnedNiveauOneCarry ∅ hEmpty (periodicIndex hf prev) := by
          simpa only [prev] using hSame (length + 1) (by omega)
        _ = -2 := by simpa only [prev] using hBasePrev
    · left
      calc
        pin.pinnedNiveauTwoCarry JAux hAuxComplementary hJAux prev =
            -pin.pinnedNiveauOneCarry ∅ hEmpty (periodicIndex hf prev) := by
          simpa only [prev] using hNegative (length + 1) (by omega)
        _ = 2 := by
          rw [show pin.pinnedNiveauOneCarry ∅ hEmpty (periodicIndex hf prev) =
            -2 by simpa only [prev] using hBasePrev]
          norm_num
  have hBoundAux : ∀ i,
      |pin.pinnedNiveauTwoCarry JAux hAuxComplementary hJAux i| ≤ 2 :=
    pin.pinnedNiveauTwoCarry_abs_le_two hp3 JAux hAuxComplementary hJAux
  let epsilonAux :=
    (Profile.niveauTwo
      (pin.niveauTwoTarget JAux hAuxComplementary hJAux)
      (pin.niveauTwoTarget_complementary JAux hAuxComplementary hJAux)).sign
        endpoint
  have hEpsilonAux : epsilonAux = 1 ∨ epsilonAux = -1 := by
    by_cases hmem : endpoint ∈
        pin.niveauTwoTarget JAux hAuxComplementary hJAux
    · right
      simp [epsilonAux, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hmem]
    · left
      simp [epsilonAux, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hmem]
  have hAuxSourceSign :
      (Profile.niveauTwo JAux hAuxComplementary).sign endpoint = 1 := by
    simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set,
      hAuxEndpoint]
  have hAuxRaw := pin.pinnedNiveauTwoCarry_spec JAux hAuxComplementary hJAux
    endpoint
  simp only [niveauTwoCarryInput] at hAuxRaw
  rw [hAuxSourceSign, hPred, hEndpointValues.1, hEndpointValues.2.1] at hAuxRaw
  have hAuxiliary :
      (epsilonAux - 1) * ((p : Int) - 1) =
        (p : Int) *
            pin.pinnedNiveauTwoCarry JAux hAuxComplementary hJAux prev -
          pin.pinnedNiveauTwoCarry JAux hAuxComplementary hJAux endpoint := by
    dsimp only [epsilonAux]
    linear_combination hAuxRaw
  let epsilonNext :=
    (Profile.niveauTwo
      (pin.niveauTwoTarget JAux hAuxComplementary hJAux)
      (pin.niveauTwoTarget_complementary JAux hAuxComplementary hJAux)).sign
        (endpoint + 1)
  have hEpsilonNext : epsilonNext = 1 ∨ epsilonNext = -1 := by
    by_cases hmem : endpoint + 1 ∈
        pin.niveauTwoTarget JAux hAuxComplementary hJAux
    · right
      simp [epsilonNext, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hmem]
    · left
      simp [epsilonNext, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hmem]
  have hAuxSourceSignNext :
      (Profile.niveauTwo JAux hAuxComplementary).sign (endpoint + 1) = -1 :=
    (Profile.sign_eq_neg_one_iff _ _).2 hAuxAfter
  have hAfterPred : endpoint + 1 - 1 = endpoint := by ring
  have hNextRaw := pin.pinnedNiveauTwoCarry_spec JAux hAuxComplementary hJAux
    (endpoint + 1)
  simp only [niveauTwoCarryInput] at hNextRaw
  rw [hAuxSourceSignNext, hAfterPred] at hNextRaw
  norm_num at hNextRaw
  have hNext :
      epsilonNext * (sigma'.periodicU hf (endpoint + 1) : Int) +
          (sigma.periodicU hf (endpoint + 1) : Int) =
        (p : Int) *
            pin.pinnedNiveauTwoCarry JAux hAuxComplementary hJAux endpoint -
          pin.pinnedNiveauTwoCarry JAux hAuxComplementary hJAux
            (endpoint + 1) := by
    dsimp only [epsilonNext]
    linear_combination hNextRaw
  apply naDifferenceEndpointBranch_impossible hp3
    (show (sigma.periodicU hf endpoint : Int) < p by
      simpa only [endpoint] using (show
        (sigma.periodicU hf
          (start + ((length + 2 : Nat) : ZMod (2 * f))) : Int) < p by
            exact_mod_cast huEndpointStrict))
    (show (0 : Int) ≤ sigma'.periodicU hf endpoint by positivity)
    (show (sigma'.periodicU hf endpoint : Int) ≤ p by
      simp only [PhantomWeight.periodicU]
      exact_mod_cast sigma'.u_le (periodicIndex hf endpoint))
    (hBoundMinus endpoint) hEpsilon hEndpoint
    (by simpa only [endpoint] using hNotEndpoint)
    hAuxPrev (hBoundAux endpoint) hEpsilonAux hAuxiliary
    (show (0 : Int) ≤ sigma'.periodicU hf (endpoint + 1) by positivity)
    (show (sigma'.periodicU hf (endpoint + 1) : Int) ≤ p by
      simp only [PhantomWeight.periodicU]
      exact_mod_cast sigma'.u_le (periodicIndex hf (endpoint + 1)))
    (show (0 : Int) ≤ sigma.periodicU hf (endpoint + 1) by positivity)
    (hBoundAux (endpoint + 1)) hEpsilonNext hNext

/-- The non-homogeneous alternative at the case-(N.a) endpoint has the unique
values asserted in the manuscript.  The paired decompositions and sharp carry
bounds first give `sPrev = 0`, `u = sNext = 1`, base successor carry zero, and
profile successor carry two.  The endpoint carry equation then rules out
profile predecessor carry two and determines the remaining target data. -/
theorem naSumEndpointBranch_values {p : Nat} (hp3 : 3 ≤ p)
    {u uTarget xBasePrev xProfilePrev xBaseNext xProfileNext
      sPrev sNext dPrev dNext epsilonTarget : Int}
    (huLower : 0 < u) (huUpper : u < p)
    (huTargetLower : 0 ≤ uTarget) (huTargetUpper : uTarget ≤ p)
    (hxBasePrev : xBasePrev = -1 ∨ xBasePrev = -2)
    (hxBaseNextUpper : xBaseNext ≤ 0)
    (hxBaseNextBound : |xBaseNext| ≤ 2)
    (hxProfileNextBound : |xProfileNext| ≤ 2)
    (hxProfileSign : xProfilePrev = xBasePrev ∨
      xProfilePrev = -xBasePrev)
    (hxProfilePrevNotNegOne : xProfilePrev ≠ -1)
    (hBasePrevDecomp : xBasePrev = sPrev - dPrev)
    (hProfilePrevDecomp : xProfilePrev = sPrev + dPrev)
    (hBaseNextDecomp : xBaseNext = sNext - dNext)
    (hProfileNextDecomp : xProfileNext = sNext + dNext)
    (hSumAlternative : -u = (p : Int) * sPrev - sNext)
    (hNotEndpoint : u - xProfileNext ≠ p)
    (hEpsilonTarget : epsilonTarget = 1 ∨ epsilonTarget = -1)
    (hTargetEquation : epsilonTarget * uTarget - u =
      (p : Int) * xProfilePrev - xProfileNext) :
    sPrev = 0 ∧ u = 1 ∧ sNext = 1 ∧ xBaseNext = 0 ∧
      xProfileNext = 2 ∧ xProfilePrev = 1 ∧ xBasePrev = -1 ∧
      uTarget = (p : Int) - 1 ∧ epsilonTarget = 1 := by
  rcases abs_le.mp hxBaseNextBound with
    ⟨hxBaseNextLower, hxBaseNextUpper⟩
  rcases abs_le.mp hxProfileNextBound with
    ⟨hxProfileNextLower, hxProfileNextUpper⟩
  have hPrevCases :
      (sPrev = 0 ∧ dPrev = 1 ∧ xBasePrev = -1 ∧ xProfilePrev = 1) ∨
      (sPrev = 0 ∧ dPrev = 2 ∧ xBasePrev = -2 ∧ xProfilePrev = 2) ∨
      (sPrev = -2 ∧ dPrev = 0 ∧ xBasePrev = -2 ∧ xProfilePrev = -2) := by
    rcases hxBasePrev with hxBasePrev | hxBasePrev <;>
      rcases hxProfileSign with hxProfileSign | hxProfileSign <;> omega
  rcases hPrevCases with hPrev | hPrev | hPrev
  · rcases hPrev with ⟨rfl, rfl, rfl, rfl⟩
    rcases hEpsilonTarget with hEpsilonTarget | hEpsilonTarget <;>
      subst epsilonTarget <;> norm_num at hTargetEquation ⊢ <;> omega
  · rcases hPrev with ⟨rfl, rfl, rfl, rfl⟩
    rcases hEpsilonTarget with hEpsilonTarget | hEpsilonTarget <;>
      subst epsilonTarget <;> norm_num at hTargetEquation ⊢ <;> omega
  · rcases hPrev with ⟨rfl, rfl, rfl, rfl⟩
    rcases hEpsilonTarget with hEpsilonTarget | hEpsilonTarget <;>
      subst epsilonTarget <;> norm_num at hTargetEquation ⊢ <;> omega

/-- At an actual niveau-one case-(N.a) endpoint, after excluding the two
immediate telescope witnesses, the pinned endpoint alternative has only its
non-homogeneous branch.  The homogeneous branch would force the profile
predecessor carry to equal the base carry; the remaining predecessor
hypothesis then forces the base value `-2`, contradicting the concrete
difference-branch theorem.  The surviving branch has exactly the endpoint
values used by the final exponent witness. -/
theorem niveauOne_naSumEndpointBranch_values_of_pinnedCarries
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (start : ZMod f)
    (hBaseNonzero : ∀ k, 1 ≤ k → k ≤ length + 1 →
      pin.pinnedNiveauOneCarry ∅ hEmpty (start + (k : ZMod f)) ≠ 0)
    (hSourceZero : ∀ i, i ≤ length →
      sigma.u (start + ((i + 1 : Nat) : ZMod f)) = 0)
    (hBasePrev :
      pin.pinnedNiveauOneCarry ∅ hEmpty
          (start + ((length + 1 : Nat) : ZMod f)) = -1 ∨
        pin.pinnedNiveauOneCarry ∅ hEmpty
          (start + ((length + 1 : Nat) : ZMod f)) = -2)
    (hBaseNextNonpositive :
      pin.pinnedNiveauOneCarry ∅ hEmpty
        (start + ((length + 2 : Nat) : ZMod f)) ≤ 0)
    (JMinus : Set (ZMod f))
    (hJMinus : Profile.niveauOne JMinus ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hJMinusEndpoint :
      start + ((length + 2 : Nat) : ZMod f) ∉ JMinus)
    (hProfilePrevNotNegOne :
      pin.pinnedNiveauOneCarry JMinus hJMinus
        (start + ((length + 1 : Nat) : ZMod f)) ≠ -1)
    (huEndpointPositive : 0 < sigma.u
      (start + ((length + 2 : Nat) : ZMod f)))
    (huEndpointStrict : sigma.u
      (start + ((length + 2 : Nat) : ZMod f)) < p)
    (hNotEndpoint :
      (sigma.u (start + ((length + 2 : Nat) : ZMod f)) : Int) -
          pin.pinnedNiveauOneCarry JMinus hJMinus
            (start + ((length + 2 : Nat) : ZMod f)) ≠ p) :
    sigma.u (start + ((length + 2 : Nat) : ZMod f)) = 1 ∧
      sigma'.u (start + ((length + 2 : Nat) : ZMod f)) = p - 1 ∧
      pin.pinnedNiveauOneCarry ∅ hEmpty
          (start + ((length + 1 : Nat) : ZMod f)) = -1 ∧
      pin.pinnedNiveauOneCarry ∅ hEmpty
          (start + ((length + 2 : Nat) : ZMod f)) = 0 ∧
      pin.pinnedNiveauOneCarry JMinus hJMinus
          (start + ((length + 1 : Nat) : ZMod f)) = 1 ∧
      pin.pinnedNiveauOneCarry JMinus hJMinus
          (start + ((length + 2 : Nat) : ZMod f)) = 2 ∧
      start + ((length + 2 : Nat) : ZMod f) ∉
        pin.niveauOneTarget JMinus hJMinus := by
  classical
  let prev : ZMod f := start + ((length + 1 : Nat) : ZMod f)
  let endpoint : ZMod f := start + ((length + 2 : Nat) : ZMod f)
  have hPred : endpoint - 1 = prev := by
    simp only [endpoint, prev]
    push_cast
    ring
  have hBaseBound : ∀ i,
      |pin.pinnedNiveauOneCarry ∅ hEmpty i| ≤ 2 :=
    (pin.pinnedNiveauOneCarry_bound_or_exception hp3 ∅ hEmpty).resolve_right
      hNotExceptional
  have hMinusBound : ∀ i,
      |pin.pinnedNiveauOneCarry JMinus hJMinus i| ≤ 2 :=
    (pin.pinnedNiveauOneCarry_bound_or_exception hp3 JMinus
      hJMinus).resolve_right hNotExceptional
  have hDichotomy :=
    pin.niveauOne_naPairedCarry_eq_or_eq_neg_on_zeroString hp3
      hNotExceptional hEmpty JMinus hJMinus start hBaseNonzero hSourceZero
  have hProfilePrevSign :
      pin.pinnedNiveauOneCarry JMinus hJMinus prev =
          pin.pinnedNiveauOneCarry ∅ hEmpty prev ∨
        pin.pinnedNiveauOneCarry JMinus hJMinus prev =
          -pin.pinnedNiveauOneCarry ∅ hEmpty prev := by
    rcases hDichotomy with hSame | hNegative
    · left
      simpa only [prev] using hSame (length + 1) (by omega)
    · right
      simpa only [prev] using hNegative (length + 1) (by omega)
  have hAlternative :=
    pin.niveauOne_naEndpointAlternative_of_pinnedCarries hp3
      hNotExceptional hEmpty JMinus hJMinus endpoint
      (by simpa only [endpoint] using hJMinusEndpoint)
  rw [hPred] at hAlternative
  rcases hAlternative with hSum | hDifference
  · have hBasePrevDecomp :
        pin.pinnedNiveauOneCarry ∅ hEmpty prev =
          pin.pairedCarrySum hEmpty (.niveauOne JMinus) hJMinus prev -
            pin.pairedCarryDifference hEmpty (.niveauOne JMinus) hJMinus
              prev := by
      have hSumTwice := pin.two_mul_pairedCarrySum hEmpty
        (.niveauOne JMinus) hJMinus prev
      have hDifferenceTwice := pin.two_mul_pairedCarryDifference hEmpty
        (.niveauOne JMinus) hJMinus prev
      simp only [sameNiveauCarry, baseCarryAt] at hSumTwice hDifferenceTwice
      omega
    have hProfilePrevDecomp :
        pin.pinnedNiveauOneCarry JMinus hJMinus prev =
          pin.pairedCarrySum hEmpty (.niveauOne JMinus) hJMinus prev +
            pin.pairedCarryDifference hEmpty (.niveauOne JMinus) hJMinus
              prev := by
      have hSumTwice := pin.two_mul_pairedCarrySum hEmpty
        (.niveauOne JMinus) hJMinus prev
      have hDifferenceTwice := pin.two_mul_pairedCarryDifference hEmpty
        (.niveauOne JMinus) hJMinus prev
      simp only [sameNiveauCarry, baseCarryAt] at hSumTwice hDifferenceTwice
      omega
    have hBaseNextDecomp :
        pin.pinnedNiveauOneCarry ∅ hEmpty endpoint =
          pin.pairedCarrySum hEmpty (.niveauOne JMinus) hJMinus endpoint -
            pin.pairedCarryDifference hEmpty (.niveauOne JMinus) hJMinus
              endpoint := by
      have hSumTwice := pin.two_mul_pairedCarrySum hEmpty
        (.niveauOne JMinus) hJMinus endpoint
      have hDifferenceTwice := pin.two_mul_pairedCarryDifference hEmpty
        (.niveauOne JMinus) hJMinus endpoint
      simp only [sameNiveauCarry, baseCarryAt] at hSumTwice hDifferenceTwice
      omega
    have hProfileNextDecomp :
        pin.pinnedNiveauOneCarry JMinus hJMinus endpoint =
          pin.pairedCarrySum hEmpty (.niveauOne JMinus) hJMinus endpoint +
            pin.pairedCarryDifference hEmpty (.niveauOne JMinus) hJMinus
              endpoint := by
      have hSumTwice := pin.two_mul_pairedCarrySum hEmpty
        (.niveauOne JMinus) hJMinus endpoint
      have hDifferenceTwice := pin.two_mul_pairedCarryDifference hEmpty
        (.niveauOne JMinus) hJMinus endpoint
      simp only [sameNiveauCarry, baseCarryAt] at hSumTwice hDifferenceTwice
      omega
    let epsilonTarget :=
      (Profile.niveauOne (pin.niveauOneTarget JMinus hJMinus)).sign endpoint
    have hEpsilonTarget : epsilonTarget = 1 ∨ epsilonTarget = -1 := by
      by_cases hmem : endpoint ∈ pin.niveauOneTarget JMinus hJMinus
      · right
        simp [epsilonTarget, Profile.sign, Profile.indicator,
          Profile.Contains, Profile.set, hmem]
      · left
        simp [epsilonTarget, Profile.sign, Profile.indicator,
          Profile.Contains, Profile.set, hmem]
    have hSourceSign : (Profile.niveauOne JMinus).sign endpoint = 1 := by
      have hEndpointNotMem : endpoint ∉ JMinus := by
        simpa only [endpoint] using hJMinusEndpoint
      simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set,
        hEndpointNotMem]
    have hEndpointRaw :=
      pin.pinnedNiveauOneCarry_spec JMinus hJMinus endpoint
    simp only [niveauOneCarryInput] at hEndpointRaw
    rw [hSourceSign, hPred] at hEndpointRaw
    have hTargetEquation :
        epsilonTarget * (sigma'.u endpoint : Int) -
            (sigma.u endpoint : Int) =
          (p : Int) * pin.pinnedNiveauOneCarry JMinus hJMinus prev -
            pin.pinnedNiveauOneCarry JMinus hJMinus endpoint := by
      dsimp only [epsilonTarget]
      linear_combination hEndpointRaw
    have hValues := naSumEndpointBranch_values hp3
      (show (0 : Int) < sigma.u endpoint by
        simpa only [endpoint] using (show
          (0 : Int) < sigma.u
              (start + ((length + 2 : Nat) : ZMod f)) by
            exact_mod_cast huEndpointPositive))
      (show (sigma.u endpoint : Int) < p by
        simpa only [endpoint] using (show
          (sigma.u (start + ((length + 2 : Nat) : ZMod f)) : Int) < p by
            exact_mod_cast huEndpointStrict))
      (show (0 : Int) ≤ sigma'.u endpoint by positivity)
      (show (sigma'.u endpoint : Int) ≤ p by
        exact_mod_cast sigma'.u_le endpoint)
      (by simpa only [prev] using hBasePrev)
      (by simpa only [endpoint] using hBaseNextNonpositive)
      (hBaseBound endpoint) (hMinusBound endpoint)
      hProfilePrevSign
      (by simpa only [prev] using hProfilePrevNotNegOne)
      hBasePrevDecomp hProfilePrevDecomp hBaseNextDecomp
      hProfileNextDecomp hSum
      (by simpa only [endpoint] using hNotEndpoint)
      hEpsilonTarget hTargetEquation
    have huSource : sigma.u endpoint = 1 := by
      exact_mod_cast hValues.2.1
    have huTargetCast :
        (sigma'.u endpoint : Int) = ((p - 1 : Nat) : Int) := by
      rw [Nat.cast_sub (by omega : 1 ≤ p)]
      exact hValues.2.2.2.2.2.2.2.1
    have huTarget : sigma'.u endpoint = p - 1 := by
      exact_mod_cast huTargetCast
    have hTargetOmit : endpoint ∉ pin.niveauOneTarget JMinus hJMinus := by
      intro hmem
      have hSign : epsilonTarget = -1 := by
        exact (Profile.sign_eq_neg_one_iff _ _).2 hmem
      rw [hValues.2.2.2.2.2.2.2.2] at hSign
      norm_num at hSign
    simpa only [prev, endpoint] using
      And.intro huSource (And.intro huTarget
        (And.intro hValues.2.2.2.2.2.2.1
          (And.intro hValues.2.2.2.1
            (And.intro hValues.2.2.2.2.2.1
              (And.intro hValues.2.2.2.2.1 hTargetOmit)))))
  · have hProfilePrevEq :
        pin.pinnedNiveauOneCarry JMinus hJMinus prev =
          pin.pinnedNiveauOneCarry ∅ hEmpty prev := by
      have hTwice := pin.two_mul_pairedCarryDifference hEmpty
        (.niveauOne JMinus) hJMinus prev
      simp only [sameNiveauCarry, baseCarryAt, hDifference.1] at hTwice
      omega
    have hBasePrevNegTwo :
        pin.pinnedNiveauOneCarry ∅ hEmpty prev = -2 := by
      rcases hBasePrev with hBasePrev | hBasePrev
      · exfalso
        apply hProfilePrevNotNegOne
        simpa only [prev, hProfilePrevEq] using hBasePrev
      · simpa only [prev] using hBasePrev
    exfalso
    apply pin.niveauOne_naDifferenceEndpointBranch_impossible_of_pinnedCarries
      hp3 hsubset hNotExceptional hEmpty start hBaseNonzero hSourceZero
      (by simpa only [prev] using hBasePrevNegTwo) JMinus hJMinus
      hJMinusEndpoint
      (by simpa only [prev, endpoint] using hDifference)
      huEndpointPositive huEndpointStrict hNotEndpoint

/-- The doubled-index analogue of
`niveauOne_naSumEndpointBranch_values_of_pinnedCarries`.  The paired
decompositions compare the complementary niveau-two carry with the periodic
empty-profile carry.  The homogeneous alternative is eliminated by the
concrete niveau-two difference-branch theorem, leaving the same unique
endpoint values and target omission. -/
theorem niveauTwo_naSumEndpointBranch_values_of_pinnedCarries
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hNoncritical : sigma' ≠ PhantomWeight.critical p f sigma'.t)
    (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (start : ZMod (2 * f))
    (hBaseNonzero : ∀ k, 1 ≤ k → k ≤ length + 1 →
      pin.pinnedNiveauOneCarry ∅ hEmpty
        (periodicIndex hf (start + (k : ZMod (2 * f)))) ≠ 0)
    (hSourceZero : ∀ i, i ≤ length →
      sigma.periodicU hf
        (start + ((i + 1 : Nat) : ZMod (2 * f))) = 0)
    (hBasePrev :
      pin.pinnedNiveauOneCarry ∅ hEmpty
          (periodicIndex hf
            (start + ((length + 1 : Nat) : ZMod (2 * f)))) = -1 ∨
        pin.pinnedNiveauOneCarry ∅ hEmpty
          (periodicIndex hf
            (start + ((length + 1 : Nat) : ZMod (2 * f)))) = -2)
    (hBaseNextNonpositive :
      pin.pinnedNiveauOneCarry ∅ hEmpty
        (periodicIndex hf
          (start + ((length + 2 : Nat) : ZMod (2 * f)))) ≤ 0)
    (JMinus : Set (ZMod (2 * f)))
    (hMinusComplementary : ∀ i, i ∈ JMinus ↔ i + f ∉ JMinus)
    (hJMinus : Profile.niveauTwo JMinus hMinusComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hJMinusEndpoint :
      start + ((length + 2 : Nat) : ZMod (2 * f)) ∉ JMinus)
    (hProfilePrevNotNegOne :
      pin.pinnedNiveauTwoCarry JMinus hMinusComplementary hJMinus
        (start + ((length + 1 : Nat) : ZMod (2 * f))) ≠ -1)
    (huEndpointPositive : 0 < sigma.periodicU hf
      (start + ((length + 2 : Nat) : ZMod (2 * f))))
    (huEndpointStrict : sigma.periodicU hf
      (start + ((length + 2 : Nat) : ZMod (2 * f))) < p)
    (hNotEndpoint :
      (sigma.periodicU hf
          (start + ((length + 2 : Nat) : ZMod (2 * f))) : Int) -
        pin.pinnedNiveauTwoCarry JMinus hMinusComplementary hJMinus
          (start + ((length + 2 : Nat) : ZMod (2 * f))) ≠ p) :
    sigma.periodicU hf
        (start + ((length + 2 : Nat) : ZMod (2 * f))) = 1 ∧
      sigma'.periodicU hf
        (start + ((length + 2 : Nat) : ZMod (2 * f))) = p - 1 ∧
      pin.pinnedNiveauOneCarry ∅ hEmpty
          (periodicIndex hf
            (start + ((length + 1 : Nat) : ZMod (2 * f)))) = -1 ∧
      pin.pinnedNiveauOneCarry ∅ hEmpty
          (periodicIndex hf
            (start + ((length + 2 : Nat) : ZMod (2 * f)))) = 0 ∧
      pin.pinnedNiveauTwoCarry JMinus hMinusComplementary hJMinus
          (start + ((length + 1 : Nat) : ZMod (2 * f))) = 1 ∧
      pin.pinnedNiveauTwoCarry JMinus hMinusComplementary hJMinus
          (start + ((length + 2 : Nat) : ZMod (2 * f))) = 2 ∧
      start + ((length + 2 : Nat) : ZMod (2 * f)) ∉
        pin.niveauTwoTarget JMinus hMinusComplementary hJMinus := by
  classical
  letI : NeZero f := ⟨by omega⟩
  letI : NeZero (2 * f) := ⟨by omega⟩
  letI : Fact (1 < 2 * f) := ⟨by omega⟩
  let prev : ZMod (2 * f) :=
    start + ((length + 1 : Nat) : ZMod (2 * f))
  let endpoint : ZMod (2 * f) :=
    start + ((length + 2 : Nat) : ZMod (2 * f))
  have hPred : endpoint - 1 = prev := by
    simp only [endpoint, prev]
    push_cast
    ring
  have hBaseBound : ∀ i,
      |pin.pinnedNiveauOneCarry ∅ hEmpty i| ≤ 2 :=
    (pin.pinnedNiveauOneCarry_bound_or_exception hp3 ∅ hEmpty).resolve_right
      hNotExceptional
  have hMinusBound : ∀ i,
      |pin.pinnedNiveauTwoCarry JMinus hMinusComplementary hJMinus i| ≤ 2 :=
    pin.pinnedNiveauTwoCarry_abs_le_two hp3 JMinus hMinusComplementary hJMinus
  have hDichotomy :=
    pin.niveauTwo_naPairedCarry_eq_or_eq_neg_on_zeroString hp3
      hNotExceptional hEmpty JMinus hMinusComplementary hJMinus start
      hBaseNonzero hSourceZero
  have hProfilePrevSign :
      pin.pinnedNiveauTwoCarry JMinus hMinusComplementary hJMinus prev =
          pin.pinnedNiveauOneCarry ∅ hEmpty (periodicIndex hf prev) ∨
        pin.pinnedNiveauTwoCarry JMinus hMinusComplementary hJMinus prev =
          -pin.pinnedNiveauOneCarry ∅ hEmpty (periodicIndex hf prev) := by
    rcases hDichotomy with hSame | hNegative
    · left
      simpa only [prev] using hSame (length + 1) (by omega)
    · right
      simpa only [prev] using hNegative (length + 1) (by omega)
  have hAlternative :=
    pin.niveauTwo_naEndpointAlternative_of_pinnedCarries hp3
      hNotExceptional hEmpty JMinus hMinusComplementary hJMinus endpoint
      (by simpa only [endpoint] using hJMinusEndpoint)
  rw [hPred] at hAlternative
  rcases hAlternative with hSum | hDifference
  · have hBasePrevDecomp :
        pin.pinnedNiveauOneCarry ∅ hEmpty (periodicIndex hf prev) =
          pin.pairedCarrySum hEmpty
              (.niveauTwo JMinus hMinusComplementary) hJMinus prev -
            pin.pairedCarryDifference hEmpty
              (.niveauTwo JMinus hMinusComplementary) hJMinus prev := by
      have hSumTwice := pin.two_mul_pairedCarrySum hEmpty
        (.niveauTwo JMinus hMinusComplementary) hJMinus prev
      have hDifferenceTwice := pin.two_mul_pairedCarryDifference hEmpty
        (.niveauTwo JMinus hMinusComplementary) hJMinus prev
      simp only [sameNiveauCarry, baseCarryAt] at hSumTwice hDifferenceTwice
      omega
    have hProfilePrevDecomp :
        pin.pinnedNiveauTwoCarry JMinus hMinusComplementary hJMinus prev =
          pin.pairedCarrySum hEmpty
              (.niveauTwo JMinus hMinusComplementary) hJMinus prev +
            pin.pairedCarryDifference hEmpty
              (.niveauTwo JMinus hMinusComplementary) hJMinus prev := by
      have hSumTwice := pin.two_mul_pairedCarrySum hEmpty
        (.niveauTwo JMinus hMinusComplementary) hJMinus prev
      have hDifferenceTwice := pin.two_mul_pairedCarryDifference hEmpty
        (.niveauTwo JMinus hMinusComplementary) hJMinus prev
      simp only [sameNiveauCarry, baseCarryAt] at hSumTwice hDifferenceTwice
      omega
    have hBaseNextDecomp :
        pin.pinnedNiveauOneCarry ∅ hEmpty (periodicIndex hf endpoint) =
          pin.pairedCarrySum hEmpty
              (.niveauTwo JMinus hMinusComplementary) hJMinus endpoint -
            pin.pairedCarryDifference hEmpty
              (.niveauTwo JMinus hMinusComplementary) hJMinus endpoint := by
      have hSumTwice := pin.two_mul_pairedCarrySum hEmpty
        (.niveauTwo JMinus hMinusComplementary) hJMinus endpoint
      have hDifferenceTwice := pin.two_mul_pairedCarryDifference hEmpty
        (.niveauTwo JMinus hMinusComplementary) hJMinus endpoint
      simp only [sameNiveauCarry, baseCarryAt] at hSumTwice hDifferenceTwice
      omega
    have hProfileNextDecomp :
        pin.pinnedNiveauTwoCarry JMinus hMinusComplementary hJMinus endpoint =
          pin.pairedCarrySum hEmpty
              (.niveauTwo JMinus hMinusComplementary) hJMinus endpoint +
            pin.pairedCarryDifference hEmpty
              (.niveauTwo JMinus hMinusComplementary) hJMinus endpoint := by
      have hSumTwice := pin.two_mul_pairedCarrySum hEmpty
        (.niveauTwo JMinus hMinusComplementary) hJMinus endpoint
      have hDifferenceTwice := pin.two_mul_pairedCarryDifference hEmpty
        (.niveauTwo JMinus hMinusComplementary) hJMinus endpoint
      simp only [sameNiveauCarry, baseCarryAt] at hSumTwice hDifferenceTwice
      omega
    let epsilonTarget :=
      (Profile.niveauTwo
        (pin.niveauTwoTarget JMinus hMinusComplementary hJMinus)
        (pin.niveauTwoTarget_complementary JMinus hMinusComplementary
          hJMinus)).sign endpoint
    have hEpsilonTarget : epsilonTarget = 1 ∨ epsilonTarget = -1 := by
      by_cases hmem : endpoint ∈
          pin.niveauTwoTarget JMinus hMinusComplementary hJMinus
      · right
        simp [epsilonTarget, Profile.sign, Profile.indicator,
          Profile.Contains, Profile.set, hmem]
      · left
        simp [epsilonTarget, Profile.sign, Profile.indicator,
          Profile.Contains, Profile.set, hmem]
    have hSourceSign :
        (Profile.niveauTwo JMinus hMinusComplementary).sign endpoint = 1 := by
      have hEndpointNotMem : endpoint ∉ JMinus := by
        simpa only [endpoint] using hJMinusEndpoint
      simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set,
        hEndpointNotMem]
    have hEndpointRaw := pin.pinnedNiveauTwoCarry_spec JMinus
      hMinusComplementary hJMinus endpoint
    simp only [niveauTwoCarryInput] at hEndpointRaw
    rw [hSourceSign, hPred] at hEndpointRaw
    have hTargetEquation :
        epsilonTarget * (sigma'.periodicU hf endpoint : Int) -
            (sigma.periodicU hf endpoint : Int) =
          (p : Int) *
              pin.pinnedNiveauTwoCarry JMinus hMinusComplementary hJMinus
                prev -
            pin.pinnedNiveauTwoCarry JMinus hMinusComplementary hJMinus
              endpoint := by
      dsimp only [epsilonTarget]
      linear_combination hEndpointRaw
    have hValues := naSumEndpointBranch_values hp3
      (show (0 : Int) < sigma.periodicU hf endpoint by
        simpa only [endpoint] using (show
          (0 : Int) < sigma.periodicU hf
              (start + ((length + 2 : Nat) : ZMod (2 * f))) by
            exact_mod_cast huEndpointPositive))
      (show (sigma.periodicU hf endpoint : Int) < p by
        simpa only [endpoint] using (show
          (sigma.periodicU hf
              (start + ((length + 2 : Nat) : ZMod (2 * f))) : Int) < p by
            exact_mod_cast huEndpointStrict))
      (show (0 : Int) ≤ sigma'.periodicU hf endpoint by positivity)
      (show (sigma'.periodicU hf endpoint : Int) ≤ p by
        simp only [PhantomWeight.periodicU]
        exact_mod_cast sigma'.u_le (periodicIndex hf endpoint))
      (by simpa only [prev] using hBasePrev)
      (by simpa only [endpoint] using hBaseNextNonpositive)
      (hBaseBound (periodicIndex hf endpoint)) (hMinusBound endpoint)
      hProfilePrevSign
      (by simpa only [prev] using hProfilePrevNotNegOne)
      hBasePrevDecomp hProfilePrevDecomp hBaseNextDecomp
      hProfileNextDecomp hSum
      (by simpa only [endpoint] using hNotEndpoint)
      hEpsilonTarget hTargetEquation
    have huSource : sigma.periodicU hf endpoint = 1 := by
      exact_mod_cast hValues.2.1
    have huTargetCast :
        (sigma'.periodicU hf endpoint : Int) = ((p - 1 : Nat) : Int) := by
      rw [Nat.cast_sub (by omega : 1 ≤ p)]
      exact hValues.2.2.2.2.2.2.2.1
    have huTarget : sigma'.periodicU hf endpoint = p - 1 := by
      exact_mod_cast huTargetCast
    have hTargetOmit : endpoint ∉
        pin.niveauTwoTarget JMinus hMinusComplementary hJMinus := by
      intro hmem
      have hSign : epsilonTarget = -1 := by
        exact (Profile.sign_eq_neg_one_iff _ _).2 hmem
      rw [hValues.2.2.2.2.2.2.2.2] at hSign
      norm_num at hSign
    simpa only [prev, endpoint] using
      And.intro huSource (And.intro huTarget
        (And.intro hValues.2.2.2.2.2.2.1
          (And.intro hValues.2.2.2.1
            (And.intro hValues.2.2.2.2.2.1
              (And.intro hValues.2.2.2.2.1 hTargetOmit)))))
  · have hProfilePrevEq :
        pin.pinnedNiveauTwoCarry JMinus hMinusComplementary hJMinus prev =
          pin.pinnedNiveauOneCarry ∅ hEmpty (periodicIndex hf prev) := by
      have hTwice := pin.two_mul_pairedCarryDifference hEmpty
        (.niveauTwo JMinus hMinusComplementary) hJMinus prev
      simp only [sameNiveauCarry, baseCarryAt, hDifference.1] at hTwice
      omega
    have hBasePrevNegTwo :
        pin.pinnedNiveauOneCarry ∅ hEmpty (periodicIndex hf prev) = -2 := by
      rcases hBasePrev with hBasePrev | hBasePrev
      · exfalso
        apply hProfilePrevNotNegOne
        simpa only [prev, hProfilePrevEq] using hBasePrev
      · simpa only [prev] using hBasePrev
    exfalso
    apply pin.niveauTwo_naDifferenceEndpointBranch_impossible_of_pinnedCarries
      hp3 hsubset hNoncritical hNotExceptional hEmpty start hBaseNonzero
      hSourceZero (by simpa only [prev] using hBasePrevNegTwo)
      JMinus hMinusComplementary hJMinus hJMinusEndpoint
      (by simpa only [prev, endpoint] using hDifference)
      huEndpointPositive huEndpointStrict hNotEndpoint

/-- In the remaining case-(N.a) endpoint branch, omitting the coordinate two
steps after the operation would make the corresponding carry equation equal
`2p`; its left side is at most `p + 2`, which is strictly smaller for
`p ≥ 3`. -/
theorem naNextCoordinate_not_omitted {p : Nat} (hp3 : 3 ≤ p)
    {uTarget uSource x epsilon : Int}
    (huTargetLower : 0 ≤ uTarget) (huTargetUpper : uTarget ≤ p)
    (huSourceLower : 0 ≤ uSource)
    (hxUpper : x ≤ 2) (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hEquation : epsilon * uTarget - uSource + x = 2 * (p : Int)) : False := by
  rcases hEpsilon with hEpsilon | hEpsilon <;> subst epsilon <;>
    norm_num at hEquation <;> omega

/-- After the preceding membership is known, the next carry equation excludes
the value `-2`.  Applying the three-value form of `lem:two-values` to
`0`, `2`, and the negative of this carry excludes `2`, so the carry is zero.
The final endpoint equation then uniquely determines the target sign and the
preceding carry. -/
theorem naFinalProfileCarry_values {p : Nat} (hp3 : 3 ≤ p)
    {uTarget uSource xAfter epsilonNext xNext : Int}
    (huTargetLower : 0 ≤ uTarget) (huTargetUpper : uTarget ≤ p)
    (huSourceLower : 0 ≤ uSource)
    (hxAfter : |xAfter| ≤ 2)
    (hEpsilonNext : epsilonNext = 1 ∨ epsilonNext = -1)
    (hxNext : xNext = -2 ∨ xNext = 0 ∨ xNext = 2)
    (hNext : epsilonNext * uTarget + uSource + xAfter =
      (p : Int) * xNext)
    (hAtMostTwo : (0 : Int) = 2 ∨ 0 = -xNext ∨ 2 = -xNext)
    {epsilonFinal xPrev : Int}
    (hEpsilonFinal : epsilonFinal = 1 ∨ epsilonFinal = -1)
    (hxPrev : |xPrev| ≤ 2)
    (hFinal : epsilonFinal * ((p : Int) - 1) + 1 =
      (p : Int) * xPrev) :
    xNext = 0 ∧ epsilonFinal = 1 ∧ xPrev = 1 := by
  rcases abs_le.mp hxAfter with ⟨hxAfterLower, hxAfterUpper⟩
  have hxNextNotNegTwo : xNext ≠ -2 := by
    intro hx
    subst xNext
    rcases hEpsilonNext with hEpsilonNext | hEpsilonNext <;>
      subst epsilonNext <;> norm_num at hNext <;> omega
  have hxNextZero : xNext = 0 := by
    rcases hxNext with hxNext | hxNext | hxNext
    · exact False.elim (hxNextNotNegTwo hxNext)
    · exact hxNext
    · subst xNext
      norm_num at hAtMostTwo
  refine ⟨hxNextZero, ?_⟩
  rcases abs_le.mp hxPrev with ⟨hxPrevLower, hxPrevUpper⟩
  rcases hEpsilonFinal with hEpsilonFinal | hEpsilonFinal <;>
    subst epsilonFinal <;> norm_num at hFinal
  · constructor
    · rfl
    · interval_cases xPrev <;> norm_num at hFinal ⊢ <;> omega
  · interval_cases xPrev <;> norm_num at hFinal <;> omega

/-- A form of the final case-(N.a) carry calculation retaining the terminal
carry in the last carry equation.  The preceding equation and
`lem:two-values` first force that terminal carry to vanish, reducing to
`naFinalProfileCarry_values`. -/
theorem naFinalProfileCarry_values_with_terminal {p : Nat} (hp3 : 3 ≤ p)
    {uTarget uSource xAfter epsilonNext xNext : Int}
    (huTargetLower : 0 ≤ uTarget) (huTargetUpper : uTarget ≤ p)
    (huSourceLower : 0 ≤ uSource)
    (hxAfter : |xAfter| ≤ 2)
    (hEpsilonNext : epsilonNext = 1 ∨ epsilonNext = -1)
    (hxNext : xNext = -2 ∨ xNext = 0 ∨ xNext = 2)
    (hNext : epsilonNext * uTarget + uSource + xAfter =
      (p : Int) * xNext)
    (hAtMostTwo : (0 : Int) = 2 ∨ 0 = -xNext ∨ 2 = -xNext)
    {epsilonFinal xPrev : Int}
    (hEpsilonFinal : epsilonFinal = 1 ∨ epsilonFinal = -1)
    (hxPrev : |xPrev| ≤ 2)
    (hFinal : epsilonFinal * ((p : Int) - 1) + 1 =
      (p : Int) * xPrev - xNext) :
    xNext = 0 ∧ epsilonFinal = 1 ∧ xPrev = 1 := by
  have hxNextNotNegTwo : xNext ≠ -2 := by
    intro hx
    subst xNext
    rcases abs_le.mp hxAfter with ⟨hxAfterLower, hxAfterUpper⟩
    rcases hEpsilonNext with hEpsilonNext | hEpsilonNext <;>
      subst epsilonNext <;> norm_num at hNext <;> omega
  have hxNextZero : xNext = 0 := by
    rcases hxNext with hxNext | hxNext | hxNext
    · exact False.elim (hxNextNotNegTwo hxNext)
    · exact hxNext
    · subst xNext
      norm_num at hAtMostTwo
  rw [hxNextZero] at hFinal
  have hFinal' : epsilonFinal * ((p : Int) - 1) + 1 =
      (p : Int) * xPrev := by
    simpa only [sub_zero] using hFinal
  exact naFinalProfileCarry_values hp3 huTargetLower huTargetUpper
    huSourceLower hxAfter hEpsilonNext hxNext hNext hAtMostTwo
    hEpsilonFinal hxPrev hFinal'

/-- In the hard niveau-one profile of case (N.a), the actual three pinned
profiles carrying the values `0`, `2`, and the signed final carry force the
successor to be omitted from the pinned target profile. -/
theorem niveauOne_naFinalTargetOmission_of_pinnedCarries
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hpOdd : Odd p)
    (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J JMinus : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hJMinus : Profile.niveauOne JMinus ∈
      compatibleProfiles hp hf chars sigma sigma')
    (j : ZMod f)
    (hJ1 : j + 1 ∈ J) (hJ2 : j + 2 ∈ J)
    (hJMinus1 : j + 1 ∉ JMinus)
    (hBaseNext : pin.pinnedNiveauOneCarry ∅ hEmpty (j + 1) = 0)
    (hMinusNext : pin.pinnedNiveauOneCarry JMinus hJMinus (j + 1) = 2)
    (huSource : sigma.u (j + 1) = 1)
    (huTarget : sigma'.u (j + 1) = p - 1) :
    j + 1 ∉ pin.niveauOneTarget J hJ := by
  have hBound : ∀ i, |pin.pinnedNiveauOneCarry J hJ i| ≤ 2 :=
    (pin.pinnedNiveauOneCarry_bound_or_exception hp3 J hJ).resolve_right
      hNotExceptional
  have hParity := pin.pairedCarry_difference_even hEmpty (.niveauOne J) hJ
    (j + 1)
  simp only [sameNiveauCarry, baseCarryAt, hBaseNext, sub_zero] at hParity
  have hxNext :
      pin.pinnedNiveauOneCarry J hJ (j + 1) = -2 ∨
        pin.pinnedNiveauOneCarry J hJ (j + 1) = 0 ∨
        pin.pinnedNiveauOneCarry J hJ (j + 1) = 2 := by
    rcases hParity with ⟨k, hk⟩
    rcases abs_le.mp (hBound (j + 1)) with ⟨hLower, hUpper⟩
    interval_cases hValue : pin.pinnedNiveauOneCarry J hJ (j + 1) <;>
      omega
  let a : ZMod (2 * f) := shiftedFirstLift hf 0 (j + 1)
  have hPeriodic : periodicIndex hf a = j + 1 := by
    simpa only [a] using periodicIndex_shiftedFirstLift hf 0 (j + 1)
  have hTwo := pin.signedPinnedCarries_atMostTwo hp3 hpOdd
    (.niveauOne ∅) (.niveauOne JMinus) (.niveauOne J)
    hEmpty hJMinus hJ a
  have hAtMostTwo :
      (0 : Int) = 2 ∨
        0 = -pin.pinnedNiveauOneCarry J hJ (j + 1) ∨
        2 = -pin.pinnedNiveauOneCarry J hJ (j + 1) := by
    simpa [signedPinnedCarryAt, hPeriodic, hBaseNext, hMinusNext,
      Profile.sign, Profile.indicator, Profile.Contains, Profile.set,
      hJ1, hJMinus1] using hTwo
  let epsilonNext :=
    (Profile.niveauOne (pin.niveauOneTarget J hJ)).sign (j + 2)
  have hEpsilonNext : epsilonNext = 1 ∨ epsilonNext = -1 := by
    by_cases hmem : j + 2 ∈ pin.niveauOneTarget J hJ
    · right
      simp [epsilonNext, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hmem]
    · left
      simp [epsilonNext, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hmem]
  have hNextRaw := pin.pinnedNiveauOneCarry_spec J hJ (j + 2)
  have hSourceSignNext : (Profile.niveauOne J).sign (j + 2) = -1 :=
    (Profile.sign_eq_neg_one_iff _ _).2 hJ2
  simp only [niveauOneCarryInput] at hNextRaw
  rw [hSourceSignNext, show j + 2 - 1 = j + 1 by ring] at hNextRaw
  norm_num at hNextRaw
  have hNext :
      epsilonNext * (sigma'.u (j + 2) : Int) +
          (sigma.u (j + 2) : Int) +
          pin.pinnedNiveauOneCarry J hJ (j + 2) =
        (p : Int) * pin.pinnedNiveauOneCarry J hJ (j + 1) := by
    dsimp only [epsilonNext]
    linear_combination hNextRaw
  let epsilonFinal :=
    (Profile.niveauOne (pin.niveauOneTarget J hJ)).sign (j + 1)
  have hEpsilonFinal : epsilonFinal = 1 ∨ epsilonFinal = -1 := by
    by_cases hmem : j + 1 ∈ pin.niveauOneTarget J hJ
    · right
      simp [epsilonFinal, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hmem]
    · left
      simp [epsilonFinal, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hmem]
  have hFinalRaw := pin.pinnedNiveauOneCarry_spec J hJ (j + 1)
  have hSourceSignFinal : (Profile.niveauOne J).sign (j + 1) = -1 :=
    (Profile.sign_eq_neg_one_iff _ _).2 hJ1
  simp only [niveauOneCarryInput] at hFinalRaw
  rw [hSourceSignFinal, show j + 1 - 1 = j by ring, huSource, huTarget]
    at hFinalRaw
  norm_num [Nat.cast_sub (by omega : 1 ≤ p)] at hFinalRaw
  have hFinal : epsilonFinal * ((p : Int) - 1) + 1 =
      (p : Int) * pin.pinnedNiveauOneCarry J hJ j -
        pin.pinnedNiveauOneCarry J hJ (j + 1) := by
    simpa only [epsilonFinal] using hFinalRaw
  have hValues := naFinalProfileCarry_values_with_terminal hp3
    (show 0 ≤ (sigma'.u (j + 2) : Int) by positivity)
    (show (sigma'.u (j + 2) : Int) ≤ p by
      exact_mod_cast sigma'.u_le (j + 2))
    (show 0 ≤ (sigma.u (j + 2) : Int) by positivity)
    (hBound (j + 2)) hEpsilonNext hxNext hNext hAtMostTwo
    hEpsilonFinal (hBound j) hFinal
  intro hTargetMem
  have hTargetSign : epsilonFinal = -1 := by
    exact (Profile.sign_eq_neg_one_iff _ _).2 hTargetMem
  rw [hValues.2.1] at hTargetSign
  norm_num at hTargetSign

/-- In the hard niveau-two profile of case (N.a), the empty, toggled, and
final compatible profiles give the three signed pinned carries used in the
manuscript.  Their comparison forces the successor to be omitted from the
actual complementary target profile. -/
theorem niveauTwo_naFinalTargetOmission_of_pinnedCarries
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hpOdd : Odd p)
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J JMinus : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hMinusComplementary : ∀ i, i ∈ JMinus ↔ i + f ∉ JMinus)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hJMinus : Profile.niveauTwo JMinus hMinusComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (a : ZMod (2 * f))
    (hJ1 : a + 1 ∈ J) (hJ2 : a + 2 ∈ J)
    (hJMinus1 : a + 1 ∉ JMinus)
    (hBaseNext : pin.pinnedNiveauOneCarry ∅ hEmpty
      (periodicIndex hf (a + 1)) = 0)
    (hMinusNext : pin.pinnedNiveauTwoCarry JMinus hMinusComplementary
      hJMinus (a + 1) = 2)
    (huSource : sigma.periodicU hf (a + 1) = 1)
    (huTarget : sigma'.periodicU hf (a + 1) = p - 1) :
    a + 1 ∉ pin.niveauTwoTarget J hComplementary hJ := by
  have hBound : ∀ i,
      |pin.pinnedNiveauTwoCarry J hComplementary hJ i| ≤ 2 :=
    pin.pinnedNiveauTwoCarry_abs_le_two hp3 J hComplementary hJ
  have hParity := pin.pairedCarry_difference_even hEmpty
    (.niveauTwo J hComplementary) hJ (a + 1)
  simp only [sameNiveauCarry, baseCarryAt, hBaseNext, sub_zero] at hParity
  have hxNext :
      pin.pinnedNiveauTwoCarry J hComplementary hJ (a + 1) = -2 ∨
        pin.pinnedNiveauTwoCarry J hComplementary hJ (a + 1) = 0 ∨
        pin.pinnedNiveauTwoCarry J hComplementary hJ (a + 1) = 2 := by
    rcases hParity with ⟨k, hk⟩
    rcases abs_le.mp (hBound (a + 1)) with ⟨hLower, hUpper⟩
    interval_cases hValue :
        pin.pinnedNiveauTwoCarry J hComplementary hJ (a + 1) <;>
      omega
  have hTwo := pin.signedPinnedCarries_atMostTwo hp3 hpOdd
    (.niveauOne ∅) (.niveauTwo JMinus hMinusComplementary)
    (.niveauTwo J hComplementary) hEmpty hJMinus hJ (a + 1)
  have hAtMostTwo :
      (0 : Int) = 2 ∨
        0 = -pin.pinnedNiveauTwoCarry J hComplementary hJ (a + 1) ∨
        2 = -pin.pinnedNiveauTwoCarry J hComplementary hJ (a + 1) := by
    simpa [signedPinnedCarryAt, hBaseNext, hMinusNext,
      Profile.sign, Profile.indicator, Profile.Contains, Profile.set,
      hJ1, hJMinus1] using hTwo
  let epsilonNext :=
    (Profile.niveauTwo (pin.niveauTwoTarget J hComplementary hJ)
      (pin.niveauTwoTarget_complementary J hComplementary hJ)).sign (a + 2)
  have hEpsilonNext : epsilonNext = 1 ∨ epsilonNext = -1 := by
    by_cases hmem : a + 2 ∈ pin.niveauTwoTarget J hComplementary hJ
    · right
      simp [epsilonNext, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hmem]
    · left
      simp [epsilonNext, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hmem]
  have hNextRaw :=
    pin.pinnedNiveauTwoCarry_spec J hComplementary hJ (a + 2)
  have hSourceSignNext :
      (Profile.niveauTwo J hComplementary).sign (a + 2) = -1 :=
    (Profile.sign_eq_neg_one_iff _ _).2 hJ2
  simp only [niveauTwoCarryInput] at hNextRaw
  rw [hSourceSignNext, show a + 2 - 1 = a + 1 by ring] at hNextRaw
  norm_num at hNextRaw
  have hNext :
      epsilonNext * (sigma'.periodicU hf (a + 2) : Int) +
          (sigma.periodicU hf (a + 2) : Int) +
          pin.pinnedNiveauTwoCarry J hComplementary hJ (a + 2) =
        (p : Int) *
          pin.pinnedNiveauTwoCarry J hComplementary hJ (a + 1) := by
    dsimp only [epsilonNext]
    linear_combination hNextRaw
  let epsilonFinal :=
    (Profile.niveauTwo (pin.niveauTwoTarget J hComplementary hJ)
      (pin.niveauTwoTarget_complementary J hComplementary hJ)).sign (a + 1)
  have hEpsilonFinal : epsilonFinal = 1 ∨ epsilonFinal = -1 := by
    by_cases hmem : a + 1 ∈ pin.niveauTwoTarget J hComplementary hJ
    · right
      simp [epsilonFinal, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hmem]
    · left
      simp [epsilonFinal, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hmem]
  have hFinalRaw :=
    pin.pinnedNiveauTwoCarry_spec J hComplementary hJ (a + 1)
  have hSourceSignFinal :
      (Profile.niveauTwo J hComplementary).sign (a + 1) = -1 :=
    (Profile.sign_eq_neg_one_iff _ _).2 hJ1
  simp only [niveauTwoCarryInput] at hFinalRaw
  rw [hSourceSignFinal, show a + 1 - 1 = a by ring, huSource, huTarget]
    at hFinalRaw
  norm_num [Nat.cast_sub (by omega : 1 ≤ p)] at hFinalRaw
  have hFinal : epsilonFinal * ((p : Int) - 1) + 1 =
      (p : Int) * pin.pinnedNiveauTwoCarry J hComplementary hJ a -
        pin.pinnedNiveauTwoCarry J hComplementary hJ (a + 1) := by
    simpa only [epsilonFinal] using hFinalRaw
  have hValues := naFinalProfileCarry_values_with_terminal hp3
    (show 0 ≤ (sigma'.periodicU hf (a + 2) : Int) by positivity)
    (show (sigma'.periodicU hf (a + 2) : Int) ≤ p by
      exact_mod_cast sigma'.u_le (periodicIndex hf (a + 2)))
    (show 0 ≤ (sigma.periodicU hf (a + 2) : Int) by positivity)
    (hBound (a + 2)) hEpsilonNext hxNext hNext hAtMostTwo
    hEpsilonFinal (hBound a) hFinal
  intro hTargetMem
  have hTargetSign : epsilonFinal = -1 := by
    exact (Profile.sign_eq_neg_one_iff _ _).2 hTargetMem
  rw [hValues.2.1] at hTargetSign
  norm_num at hTargetSign

/-- Toggling an omitted niveau-one target coordinate whose value is `p - 1`
adds exactly `(p - 1) p^{-i}` to its profile sum.  This is the target-profile
calculation in the final branch of case (N.a). -/
theorem niveauOne_naTargetSingletonToggle {p f : Nat}
    (hf : 2 ≤ f) (sigma' : PhantomWeight p f) (K : Set (ZMod f))
    (i : ZMod f) (hi : i ∉ K) (hu : sigma'.u i = p - 1) :
    niveauOneProfileSum hf sigma' (symmDiff K {i}) =
      niveauOneProfileSum hf sigma' K +
        ((p - 1 : Nat) : ZMod (p ^ f - 1)) * inversePower p f hf i := by
  rw [niveauOneProfileSum_symmDiff_eq_add_signed]
  have hfun :
      (fun k : ZMod f ↦
        ((Profile.niveauOne ({i} : Set (ZMod f))).indicator k : Int) *
          (Profile.niveauOne K).sign k * (sigma'.u k : Int)) =
        (fun k : ZMod f ↦ if k = i then ((p - 1 : Nat) : Int) else 0) := by
    funext k
    by_cases hki : k = i
    · subst k
      simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set,
        hi, hu]
    · simp [Profile.indicator, Profile.Contains, Profile.set, hki]
  rw [hfun, PhantomWeight.translationExponent_single]
  norm_num

/-- In the final niveau-one branch of case (N.a), toggling the selected source
successor and the omitted target successor produces equal concrete left
exponents.  The proof uses the actual valid `nu` operation and the pinned
source-target exponent equality. -/
theorem niveauOne_naFinalProfileExponentWitness {p f : Nat} (hp : 1 ≤ p)
    (hf : 2 ≤ f) (sigma sigma' : PhantomWeight p f) (j : ZMod f)
    (valid : sigma.NuValid j) (J K : Set (ZMod f))
    (hj : j ∈ J) (hj1 : j + 1 ∈ J) (hK1 : j + 1 ∉ K)
    (huSource : sigma.u (j + 1) = 1)
    (huTarget : sigma'.u (j + 1) = p - 1)
    (hPinned : profileLeftExponent hf sigma (.niveauOne J) =
      profileLeftExponent hf sigma' (.niveauOne K)) :
    profileLeftExponent hf (sigma.nu hp hf j valid) (.niveauOne J) =
      profileLeftExponent hf sigma' (.niveauOne (symmDiff K {j + 1})) := by
  have hSourceToggle :
      niveauOneProfileSum hf sigma (symmDiff J {j + 1}) =
        niveauOneProfileSum hf sigma J - inversePower p f hf (j + 1) := by
    rw [niveauOneProfileSum_symmDiff_eq_add_signed]
    have hfun :
        (fun i : ZMod f ↦
          ((Profile.niveauOne ({j + 1} : Set (ZMod f))).indicator i : Int) *
            (Profile.niveauOne J).sign i * (sigma.u i : Int)) =
          (fun i : ZMod f ↦ if i = j + 1 then (-1 : Int) else 0) := by
      funext i
      by_cases hi : i = j + 1
      · subst i
        simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set,
          hj1, huSource]
      · simp [Profile.indicator, Profile.Contains, Profile.set, hi]
    rw [hfun, PhantomWeight.translationExponent_single]
    norm_num
    ring
  have hTargetToggle := niveauOne_naTargetSingletonToggle hf sigma' K
    (j + 1) hK1 huTarget
  have hBridge := niveauOne_naExponentBridge hp hf sigma j valid J hj hj1
  have hRecurrence := inversePower_succ p f hp hf j
  have hpCast : ((p - 1 : Nat) : ZMod (p ^ f - 1)) =
      (p : ZMod (p ^ f - 1)) - 1 := by
    rw [Nat.cast_sub hp]
    norm_num
  simp only [profileLeftExponent, CharacterExponent.niveauOne.injEq] at hPinned
  simp only [profileLeftExponent, CharacterExponent.niveauOne.injEq]
  rw [hBridge, hSourceToggle, hTargetToggle, hpCast, ← hRecurrence]
  linear_combination hPinned

/-- Toggling the periodic successor in an omitted niveau-two target profile
whose coordinate is `p - 1` adds `(p - 1)` times the difference of its two
half-period fundamental exponents. -/
theorem niveauTwo_naTargetPeriodicSingletonToggle
    {p f : Nat} (hf : 2 ≤ f) (sigma' : PhantomWeight p f)
    (K : Set (ZMod (2 * f))) (hK : ∀ i, i ∈ K ↔ i + f ∉ K)
    (a : ZMod (2 * f)) (ha : a ∉ K)
    (hu : sigma'.periodicU hf a = p - 1) :
    niveauTwoProfileSum hf sigma'
        (symmDiff K (periodicIndexSet hf {periodicIndex hf a})) =
      niveauTwoProfileSum hf sigma' K +
        ((p - 1 : Nat) : ZMod (p ^ (2 * f) - 1)) *
          niveauTwoFundamentalExponent p f hf a -
        ((p - 1 : Nat) : ZMod (p ^ (2 * f) - 1)) *
          niveauTwoFundamentalExponent p f hf (a + f) := by
  have hDouble : a + f + f = a := by
    calc
      a + f + f = a + (2 * f : Nat) := by
        push_cast
        ring
      _ = a := by simp
  have haHalf : a + f ∈ K := by
    apply (hK (a + f)).2
    simpa only [hDouble] using ha
  have huHalf : sigma'.periodicU hf (a + f) = p - 1 := by
    rw [PhantomWeight.periodicU, periodicIndex_add_half]
    simpa only [PhantomWeight.periodicU] using hu
  have hToggle := niveauTwoProfileSum_periodicSingletonToggle_of_mem hf sigma'
    K hK (a + f) haHalf
  rw [periodicIndex_add_half, huHalf, hDouble] at hToggle
  linear_combination hToggle

/-- In the final niveau-two branch of case (N.a), the actual `nu` operation
at a complementary source profile has the same left exponent as the target
at the periodic symmetric difference of its pinned profile. -/
theorem niveauTwo_naFinalProfileExponentWitness {p f : Nat} (hp : 2 ≤ p)
    (hf : 2 ≤ f) (sigma sigma' : PhantomWeight p f)
    (a : ZMod (2 * f))
    (valid : sigma.NuValid (periodicIndex hf a))
    (J : Set (ZMod (2 * f))) (hJ : ∀ i, i ∈ J ↔ i + f ∉ J)
    (K : Set (ZMod (2 * f))) (hK : ∀ i, i ∈ K ↔ i + f ∉ K)
    (ha : a ∈ J) (ha1 : a + 1 ∈ J) (hK1 : a + 1 ∉ K)
    (huSource : sigma.periodicU hf (a + 1) = 1)
    (huTarget : sigma'.periodicU hf (a + 1) = p - 1)
    (hPinned : profileLeftExponent hf sigma (.niveauTwo J hJ) =
      profileLeftExponent hf sigma' (.niveauTwo K hK)) :
    ∃ hL : ∀ i,
        i ∈ symmDiff K
              (periodicIndexSet hf {periodicIndex hf (a + 1)}) ↔
          i + f ∉ symmDiff K
              (periodicIndexSet hf {periodicIndex hf (a + 1)}),
      profileLeftExponent hf
          (sigma.nu (by omega) hf (periodicIndex hf a) valid)
          (.niveauTwo J hJ) =
        profileLeftExponent hf sigma'
          (.niveauTwo
            (symmDiff K (periodicIndexSet hf {periodicIndex hf (a + 1)}))
            hL) := by
  let T : Set (ZMod (2 * f)) :=
    periodicIndexSet hf {periodicIndex hf (a + 1)}
  let L : Set (ZMod (2 * f)) := symmDiff K T
  have hTPeriodic (i : ZMod (2 * f)) : i ∈ T ↔ i + f ∈ T := by
    simp [T, periodicIndexSet, periodicIndex_add_half]
  have hL : ∀ i, i ∈ L ↔ i + f ∉ L := by
    intro i
    simp only [L, Set.mem_symmDiff]
    have hKi := hK i
    have hTi := hTPeriodic i
    tauto
  refine ⟨hL, ?_⟩
  have hSourceToggle :=
    niveauTwoProfileSum_periodicSingletonToggle_of_mem hf sigma J hJ
      (a + 1) ha1
  rw [periodicIndexSet_singleton hf (a + 1), huSource] at hSourceToggle
  norm_num only [Nat.cast_one, one_mul] at hSourceToggle
  have hTargetToggle := niveauTwo_naTargetPeriodicSingletonToggle hf sigma'
    K hK (a + 1) hK1 huTarget
  have hBridge := niveauTwo_naExponentBridge hp hf sigma a valid J hJ ha ha1
  have hRecurrence := niveauTwoFundamentalExponent_succ p f (by omega) hf a
  have hHalfRecurrence :=
    niveauTwoFundamentalExponent_succ p f (by omega) hf (a + f)
  rw [show a + f + 1 = a + 1 + f by ring] at hHalfRecurrence
  have hpCast : ((p - 1 : Nat) : ZMod (p ^ (2 * f) - 1)) =
      (p : ZMod (p ^ (2 * f) - 1)) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p)]
    norm_num
  rw [hpCast] at hTargetToggle
  simp only [profileLeftExponent, CharacterExponent.niveauTwo.injEq] at hPinned
  simp only [profileLeftExponent, CharacterExponent.niveauTwo.injEq]
  change liftQPlusOne p f
        (sigma.nu (by omega) hf (periodicIndex hf a) valid).t +
      niveauTwoProfileSum hf
        (sigma.nu (by omega) hf (periodicIndex hf a) valid) J =
    liftQPlusOne p f sigma'.t + niveauTwoProfileSum hf sigma' L
  change niveauTwoProfileSum hf sigma' L = _ at hTargetToggle
  rw [hBridge, hSourceToggle, hTargetToggle]
  linear_combination hPinned - hRecurrence + hHalfRecurrence

/-- The final niveau-one case-(N.a) exponent witness specialized to the
actual target profile supplied by a pinning. -/
theorem niveauOne_naFinalPinnedProfileExponentWitness
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (j : ZMod f) (valid : sigma.NuValid j)
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hj : j ∈ J) (hj1 : j + 1 ∈ J)
    (hTargetOmit : j + 1 ∉ pin.niveauOneTarget J hJ)
    (huSource : sigma.u (j + 1) = 1)
    (huTarget : sigma'.u (j + 1) = p - 1) :
    profileLeftExponent hf (sigma.nu (by omega) hf j valid)
        (.niveauOne J) =
      profileLeftExponent hf sigma'
        (.niveauOne (symmDiff (pin.niveauOneTarget J hJ) {j + 1})) := by
  let K : Set (ZMod f) := pin.niveauOneTarget J hJ
  have hPair : profileCharacterPair hp hf chars sigma (.niveauOne J) =
      profileCharacterPair hp hf chars sigma' (.niveauOne K) := by
    rw [← pin.niveauOneTarget_spec J hJ]
    exact pin.target_pair_eq (.niveauOne J) hJ
  have hCongr := niveauOneProfileSum_congr_left_of_pair_eq hp hf chars
    sigma sigma' J K hPair
  have hPinned : profileLeftExponent hf sigma (.niveauOne J) =
      profileLeftExponent hf sigma' (.niveauOne K) := by
    simp only [profileLeftExponent, CharacterExponent.niveauOne.injEq]
    linear_combination hCongr
  exact niveauOne_naFinalProfileExponentWitness (by omega) hf sigma sigma' j
    valid J K hj hj1 hTargetOmit huSource huTarget hPinned

/-- The hard niveau-one case-(N.a) exponent witness obtained directly from
the three actual pinned carries at the endpoint. -/
theorem niveauOne_naFinalPinnedProfileExponentWitness_of_pinnedCarries
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hpOdd : Odd p)
    (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (j : ZMod f) (valid : sigma.NuValid j)
    (J JMinus : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hJMinus : Profile.niveauOne JMinus ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hj : j ∈ J) (hJ1 : j + 1 ∈ J) (hJ2 : j + 2 ∈ J)
    (hJMinus1 : j + 1 ∉ JMinus)
    (hBaseNext : pin.pinnedNiveauOneCarry ∅ hEmpty (j + 1) = 0)
    (hMinusNext : pin.pinnedNiveauOneCarry JMinus hJMinus (j + 1) = 2)
    (huSource : sigma.u (j + 1) = 1)
    (huTarget : sigma'.u (j + 1) = p - 1) :
    profileLeftExponent hf (sigma.nu (by omega) hf j valid)
        (.niveauOne J) =
      profileLeftExponent hf sigma'
        (.niveauOne (symmDiff (pin.niveauOneTarget J hJ) {j + 1})) := by
  have hTargetOmit := pin.niveauOne_naFinalTargetOmission_of_pinnedCarries
    hp3 hpOdd hNotExceptional hEmpty J JMinus hJ hJMinus j hJ1 hJ2
    hJMinus1 hBaseNext hMinusNext huSource huTarget
  exact pin.niveauOne_naFinalPinnedProfileExponentWitness j valid J hJ hj hJ1
    hTargetOmit huSource huTarget

/-- The final niveau-two case-(N.a) exponent witness specialized to the
actual complementary target profile supplied by a pinning. -/
theorem niveauTwo_naFinalPinnedProfileExponentWitness
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (a : ZMod (2 * f))
    (valid : sigma.NuValid (periodicIndex hf a))
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (ha : a ∈ J) (ha1 : a + 1 ∈ J)
    (hTargetOmit : a + 1 ∉
      pin.niveauTwoTarget J hComplementary hJ)
    (huSource : sigma.periodicU hf (a + 1) = 1)
    (huTarget : sigma'.periodicU hf (a + 1) = p - 1) :
    ∃ hL : ∀ i,
        i ∈ symmDiff (pin.niveauTwoTarget J hComplementary hJ)
              (periodicIndexSet hf {periodicIndex hf (a + 1)}) ↔
          i + f ∉ symmDiff (pin.niveauTwoTarget J hComplementary hJ)
              (periodicIndexSet hf {periodicIndex hf (a + 1)}),
      profileLeftExponent hf
          (sigma.nu (by omega) hf (periodicIndex hf a) valid)
          (.niveauTwo J hComplementary) =
        profileLeftExponent hf sigma'
          (.niveauTwo
            (symmDiff (pin.niveauTwoTarget J hComplementary hJ)
              (periodicIndexSet hf {periodicIndex hf (a + 1)})) hL) := by
  let K : Set (ZMod (2 * f)) :=
    pin.niveauTwoTarget J hComplementary hJ
  let hK : ∀ i, i ∈ K ↔ i + f ∉ K :=
    pin.niveauTwoTarget_complementary J hComplementary hJ
  have hPair :
      profileCharacterPair hp hf chars sigma (.niveauTwo J hComplementary) =
        profileCharacterPair hp hf chars sigma' (.niveauTwo K hK) := by
    rw [← pin.niveauTwoTarget_spec J hComplementary hJ]
    exact pin.target_pair_eq (.niveauTwo J hComplementary) hJ
  have hCongr := niveauTwoProfileSum_congr_left_of_pair_eq hp hf chars
    sigma sigma' J K hComplementary hK hPair
  have hPinned :
      profileLeftExponent hf sigma (.niveauTwo J hComplementary) =
        profileLeftExponent hf sigma' (.niveauTwo K hK) := by
    simp only [profileLeftExponent, CharacterExponent.niveauTwo.injEq]
    linear_combination hCongr
  exact niveauTwo_naFinalProfileExponentWitness (by omega) hf sigma sigma' a
    valid J hComplementary K hK ha ha1 hTargetOmit huSource huTarget hPinned

/-- The hard niveau-two case-(N.a) exponent witness obtained directly from
the three actual pinned carries at the doubled endpoint. -/
theorem niveauTwo_naFinalPinnedProfileExponentWitness_of_pinnedCarries
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hpOdd : Odd p)
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (a : ZMod (2 * f))
    (valid : sigma.NuValid (periodicIndex hf a))
    (J JMinus : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hMinusComplementary : ∀ i, i ∈ JMinus ↔ i + f ∉ JMinus)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hJMinus : Profile.niveauTwo JMinus hMinusComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (ha : a ∈ J) (hJ1 : a + 1 ∈ J) (hJ2 : a + 2 ∈ J)
    (hJMinus1 : a + 1 ∉ JMinus)
    (hBaseNext : pin.pinnedNiveauOneCarry ∅ hEmpty
      (periodicIndex hf (a + 1)) = 0)
    (hMinusNext : pin.pinnedNiveauTwoCarry JMinus hMinusComplementary
      hJMinus (a + 1) = 2)
    (huSource : sigma.periodicU hf (a + 1) = 1)
    (huTarget : sigma'.periodicU hf (a + 1) = p - 1) :
    ∃ hL : ∀ i,
        i ∈ symmDiff (pin.niveauTwoTarget J hComplementary hJ)
              (periodicIndexSet hf {periodicIndex hf (a + 1)}) ↔
          i + f ∉ symmDiff (pin.niveauTwoTarget J hComplementary hJ)
              (periodicIndexSet hf {periodicIndex hf (a + 1)}),
      profileLeftExponent hf
          (sigma.nu (by omega) hf (periodicIndex hf a) valid)
          (.niveauTwo J hComplementary) =
        profileLeftExponent hf sigma'
          (.niveauTwo
            (symmDiff (pin.niveauTwoTarget J hComplementary hJ)
              (periodicIndexSet hf {periodicIndex hf (a + 1)})) hL) := by
  have hTargetOmit := pin.niveauTwo_naFinalTargetOmission_of_pinnedCarries
    hp3 hpOdd hEmpty J JMinus hComplementary hMinusComplementary hJ hJMinus
    a hJ1 hJ2 hJMinus1 hBaseNext hMinusNext huSource huTarget
  exact pin.niveauTwo_naFinalPinnedProfileExponentWitness a valid J
    hComplementary hJ ha hJ1 hTargetOmit huSource huTarget

/-- The complete hard-profile case split for a niveau-one profile in case
(N.a).  The terminal-`-1` and endpoint-`p` branches use the two immediate
telescopes; the remaining endpoint alternative supplies the values needed by
the final singleton-toggle witness. -/
theorem niveauOne_naPinnedProfileExponentWitness
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hpOdd : Odd p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hNoncritical : sigma' ≠ PhantomWeight.critical p f sigma'.t)
    (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (start : ZMod f) (hLength : length + 1 < f)
    (hBaseStart : pin.pinnedNiveauOneCarry ∅ hEmpty start = 0)
    (hBaseNonzero : ∀ k, 1 ≤ k → k ≤ length + 1 →
      pin.pinnedNiveauOneCarry ∅ hEmpty (start + (k : ZMod f)) ≠ 0)
    (hBaseTerminal :
      pin.pinnedNiveauOneCarry ∅ hEmpty
          (start + (length + 1 : Nat)) = -1 ∨
        pin.pinnedNiveauOneCarry ∅ hEmpty
          (start + (length + 1 : Nat)) = -2)
    (hBaseNextNonpositive : pin.pinnedNiveauOneCarry ∅ hEmpty
      (start + (length + 2 : Nat)) ≤ 0)
    (hSourceZero : ∀ i, i ≤ length →
      sigma.u (start + (i + 1 : Nat)) = 0)
    (huEndpointPositive : 0 < sigma.u (start + (length + 2 : Nat)))
    (huEndpointStrict : sigma.u (start + (length + 2 : Nat)) < p)
    (valid : sigma.NuValid (start + (length + 1 : Nat)))
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hJPrev : start + (length + 1 : Nat) ∈ J)
    (hJEndpoint : start + (length + 2 : Nat) ∈ J) :
    ∃ K : Set (ZMod f),
      profileLeftExponent hf
          (sigma.nu (by omega) hf (start + (length + 1 : Nat)) valid)
          (.niveauOne J) =
        profileLeftExponent hf sigma' (.niveauOne K) := by
  classical
  let prev : ZMod f := start + (length + 1 : Nat)
  let endpoint : ZMod f := start + (length + 2 : Nat)
  let JMinus : Set (ZMod f) := symmDiff J {endpoint}
  obtain ⟨hJMinus, hJMinusEndpoint, hCarryDichotomy, hTerminalClass⟩ :=
    pin.niveauOne_naToggledProfileCarryDichotomy hp3 hsubset hNoncritical
      hNotExceptional hEmpty start J hJEndpoint hBaseNonzero hSourceZero
      hBaseTerminal
  have hMinusStart : pin.pinnedNiveauOneCarry JMinus hJMinus start = 0 := by
    rcases hCarryDichotomy with hSame | hNegative
    · simpa only [JMinus, Nat.cast_zero, add_zero, hBaseStart] using
        hSame 0 (by omega)
    · simpa only [JMinus, Nat.cast_zero, add_zero, hBaseStart, neg_zero] using
        hNegative 0 (by omega)
  by_cases hTerminal :
      pin.pinnedNiveauOneCarry JMinus hJMinus prev = -1
  · exact pin.niveauOne_naTerminalNegOnePinnedProfileExponentWitness start
      hLength valid J hJPrev hJEndpoint hJMinus hSourceZero hMinusStart
      (by simpa only [prev] using hTerminal)
  · have _hTerminalClass := hTerminalClass (by
      simpa only [JMinus, prev] using hTerminal)
    by_cases hEndpoint :
        (sigma.u endpoint : Int) -
            pin.pinnedNiveauOneCarry JMinus hJMinus endpoint = p
    · exact pin.niveauOne_naEndpointPPinnedProfileExponentWitness start
        hLength valid J hJPrev hJEndpoint hJMinus hJMinusEndpoint
        huEndpointStrict hSourceZero hMinusStart
        (by simpa only [JMinus, endpoint] using hEndpoint)
    · have hValues :=
        pin.niveauOne_naSumEndpointBranch_values_of_pinnedCarries hp3
          hsubset hNotExceptional hEmpty start hBaseNonzero hSourceZero
          hBaseTerminal hBaseNextNonpositive JMinus hJMinus
          hJMinusEndpoint hTerminal huEndpointPositive huEndpointStrict
          hEndpoint
      rcases hValues with
        ⟨huSource, huTarget, _hBasePrev, hBaseNext, _hMinusPrev,
          hMinusNext, _hTargetOmit⟩
      have hJNext : prev + 2 ∈ J := by
        by_contra hNextNotMem
        have hEndpointEq : prev + 1 = endpoint := by
          simp only [prev, endpoint]
          push_cast
          ring
        have hNextNeEndpoint : prev + 2 ≠ endpoint := by
          intro hEq
          have hOne : (1 : ZMod f) ≠ 0 := by
            rw [Ne, ZMod.one_eq_zero_iff]
            omega
          apply hOne
          calc
            1 = (prev + 2) - endpoint := by rw [← hEndpointEq]; ring
            _ = 0 := by rw [hEq]; ring
        have hNextNotMinus : prev + 2 ∉ JMinus := by
          simp [JMinus, Set.mem_symmDiff, hNextNotMem, hNextNeEndpoint]
        have hMinusBound :
            |pin.pinnedNiveauOneCarry JMinus hJMinus (prev + 2)| ≤ 2 :=
          (pin.pinnedNiveauOneCarry_bound_or_exception hp3 JMinus
            hJMinus).resolve_right hNotExceptional (prev + 2)
        let epsilonTarget :=
          (Profile.niveauOne (pin.niveauOneTarget JMinus hJMinus)).sign
            (prev + 2)
        have hEpsilonTarget : epsilonTarget = 1 ∨ epsilonTarget = -1 := by
          by_cases hmem : prev + 2 ∈ pin.niveauOneTarget JMinus hJMinus
          · right
            simp [epsilonTarget, Profile.sign, Profile.indicator,
              Profile.Contains, Profile.set, hmem]
          · left
            simp [epsilonTarget, Profile.sign, Profile.indicator,
              Profile.Contains, Profile.set, hmem]
        have hSourceSign : (Profile.niveauOne JMinus).sign (prev + 2) = 1 := by
          simp [Profile.sign, Profile.indicator, Profile.Contains,
            Profile.set, hNextNotMinus]
        have hRaw := pin.pinnedNiveauOneCarry_spec JMinus hJMinus (prev + 2)
        simp only [niveauOneCarryInput] at hRaw
        rw [hSourceSign, show prev + 2 - 1 = prev + 1 by ring,
          hEndpointEq, hMinusNext] at hRaw
        have hEquation :
            epsilonTarget * (sigma'.u (prev + 2) : Int) -
                (sigma.u (prev + 2) : Int) +
                pin.pinnedNiveauOneCarry JMinus hJMinus (prev + 2) =
              2 * (p : Int) := by
          dsimp only [epsilonTarget]
          linear_combination hRaw
        exact naNextCoordinate_not_omitted hp3
          (show 0 ≤ (sigma'.u (prev + 2) : Int) by positivity)
          (show (sigma'.u (prev + 2) : Int) ≤ p by
            exact_mod_cast sigma'.u_le (prev + 2))
          (show 0 ≤ (sigma.u (prev + 2) : Int) by positivity)
          (abs_le.mp hMinusBound).2 hEpsilonTarget hEquation
      have hPrevSucc : prev + 1 = endpoint := by
        simp only [prev, endpoint]
        push_cast
        ring
      have hFinal :=
        pin.niveauOne_naFinalPinnedProfileExponentWitness_of_pinnedCarries
        hp3 hpOdd hNotExceptional hEmpty prev valid J JMinus hJ hJMinus
        (by simpa only [prev] using hJPrev)
        (by rw [hPrevSucc]; exact hJEndpoint)
        hJNext (by rw [hPrevSucc]; exact hJMinusEndpoint)
        (by rw [hPrevSucc]; exact hBaseNext)
        (by rw [hPrevSucc]; exact hMinusNext)
        (by rw [hPrevSucc]; exact huSource)
        (by rw [hPrevSucc]; exact huTarget)
      exact ⟨symmDiff (pin.niveauOneTarget J hJ) {prev + 1}, by
        simpa only [prev] using hFinal⟩

/-- The complete hard-profile case split for a complementary niveau-two
profile in case (N.a), with the same two immediate telescopes and residual
final-profile witness as at niveau one. -/
theorem niveauTwo_naPinnedProfileExponentWitness
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hpOdd : Odd p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hNoncritical : sigma' ≠ PhantomWeight.critical p f sigma'.t)
    (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (start : ZMod (2 * f)) (hLength : length + 1 < f)
    (hBaseStart : pin.pinnedNiveauOneCarry ∅ hEmpty
      (periodicIndex hf start) = 0)
    (hBaseNonzero : ∀ k, 1 ≤ k → k ≤ length + 1 →
      pin.pinnedNiveauOneCarry ∅ hEmpty
        (periodicIndex hf (start + (k : ZMod (2 * f)))) ≠ 0)
    (hBaseTerminal :
      pin.pinnedNiveauOneCarry ∅ hEmpty
          (periodicIndex hf (start + (length + 1 : Nat))) = -1 ∨
        pin.pinnedNiveauOneCarry ∅ hEmpty
          (periodicIndex hf (start + (length + 1 : Nat))) = -2)
    (hBaseNextNonpositive : pin.pinnedNiveauOneCarry ∅ hEmpty
      (periodicIndex hf (start + (length + 2 : Nat))) ≤ 0)
    (hSourceZero : ∀ i, i ≤ length →
      sigma.periodicU hf (start + (i + 1 : Nat)) = 0)
    (huEndpointPositive :
      0 < sigma.periodicU hf (start + (length + 2 : Nat)))
    (huEndpointStrict :
      sigma.periodicU hf (start + (length + 2 : Nat)) < p)
    (valid : sigma.NuValid
      (periodicIndex hf (start + (length + 1 : Nat))))
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hJPrev : start + (length + 1 : Nat) ∈ J)
    (hJEndpoint : start + (length + 2 : Nat) ∈ J) :
    ∃ (K : Set (ZMod (2 * f))) (hK : ∀ i, i ∈ K ↔ i + f ∉ K),
      profileLeftExponent hf
          (sigma.nu (by omega) hf
            (periodicIndex hf (start + (length + 1 : Nat))) valid)
          (.niveauTwo J hComplementary) =
        profileLeftExponent hf sigma' (.niveauTwo K hK) := by
  classical
  letI : NeZero f := ⟨by omega⟩
  letI : NeZero (2 * f) := ⟨by omega⟩
  let prev : ZMod (2 * f) := start + (length + 1 : Nat)
  let endpoint : ZMod (2 * f) := start + (length + 2 : Nat)
  let T : Set (ZMod (2 * f)) :=
    periodicIndexSet hf {periodicIndex hf endpoint}
  let JMinus : Set (ZMod (2 * f)) := symmDiff J T
  obtain ⟨hMinusComplementary, hJMinus, hJMinusEndpoint,
      hCarryDichotomy, hTerminalClass⟩ :=
    pin.niveauTwo_naToggledProfileCarryDichotomy hp3 hsubset hNoncritical
      hNotExceptional hEmpty start J hComplementary hJEndpoint hBaseNonzero
      hSourceZero hBaseTerminal
  have hMinusStart : pin.pinnedNiveauTwoCarry JMinus
      hMinusComplementary hJMinus start = 0 := by
    rcases hCarryDichotomy with hSame | hNegative
    · simpa only [JMinus, T, Nat.cast_zero, add_zero, hBaseStart] using
        hSame 0 (by omega)
    · simpa only [JMinus, T, Nat.cast_zero, add_zero, hBaseStart, neg_zero]
        using hNegative 0 (by omega)
  by_cases hTerminal : pin.pinnedNiveauTwoCarry JMinus
      hMinusComplementary hJMinus prev = -1
  · have hMinusComplementaryPair : ∀ i,
        i ∈ symmDiff J {endpoint, endpoint + f} ↔
          i + f ∉ symmDiff J {endpoint, endpoint + f} := by
      simpa only [JMinus, T, endpoint,
        periodicIndexSet_singleton hf endpoint] using
        hMinusComplementary
    have hJMinusPair : Profile.niveauTwo
        (symmDiff J {endpoint, endpoint + f}) hMinusComplementaryPair ∈
          compatibleProfiles hp hf chars sigma sigma' := by
      simpa only [JMinus, T, endpoint,
        periodicIndexSet_singleton hf endpoint] using
        hJMinus
    exact pin.niveauTwo_naTerminalNegOnePinnedProfileExponentWitness start
      hLength valid J hComplementary hJPrev hJEndpoint
      hMinusComplementaryPair hJMinusPair hSourceZero
      (by simpa only [JMinus, T, endpoint,
          periodicIndexSet_singleton hf endpoint]
        using hMinusStart)
      (by simpa only [JMinus, T, prev, endpoint,
          periodicIndexSet_singleton hf endpoint] using hTerminal)
  · have _hTerminalClass := hTerminalClass (by
      simpa only [JMinus, T, prev] using hTerminal)
    by_cases hEndpoint :
        (sigma.periodicU hf endpoint : Int) -
            pin.pinnedNiveauTwoCarry JMinus hMinusComplementary hJMinus
              endpoint = p
    · have hMinusComplementaryPair : ∀ i,
          i ∈ symmDiff J {endpoint, endpoint + f} ↔
            i + f ∉ symmDiff J {endpoint, endpoint + f} := by
        simpa only [JMinus, T, endpoint,
          periodicIndexSet_singleton hf endpoint] using
          hMinusComplementary
      have hJMinusPair : Profile.niveauTwo
          (symmDiff J {endpoint, endpoint + f}) hMinusComplementaryPair ∈
            compatibleProfiles hp hf chars sigma sigma' := by
        simpa only [JMinus, T, endpoint,
          periodicIndexSet_singleton hf endpoint] using
          hJMinus
      exact pin.niveauTwo_naEndpointPPinnedProfileExponentWitness start
        hLength valid J hComplementary hJPrev hJEndpoint
        hMinusComplementaryPair hJMinusPair
        (by simpa only [JMinus, T, endpoint,
            periodicIndexSet_singleton hf endpoint] using hJMinusEndpoint)
        huEndpointStrict hSourceZero
        (by simpa only [JMinus, T, endpoint,
            periodicIndexSet_singleton hf endpoint] using hMinusStart)
        (by simpa only [JMinus, T, endpoint,
            periodicIndexSet_singleton hf endpoint] using hEndpoint)
    · have hValues :=
        pin.niveauTwo_naSumEndpointBranch_values_of_pinnedCarries hp3
          hsubset hNoncritical hNotExceptional hEmpty start hBaseNonzero
          hSourceZero hBaseTerminal hBaseNextNonpositive JMinus
          hMinusComplementary hJMinus hJMinusEndpoint hTerminal
          huEndpointPositive huEndpointStrict hEndpoint
      rcases hValues with
        ⟨huSource, huTarget, _hBasePrev, hBaseNext, _hMinusPrev,
          hMinusNext, _hTargetOmit⟩
      have hJNext : prev + 2 ∈ J := by
        by_contra hNextNotMem
        have hEndpointEq : prev + 1 = endpoint := by
          simp only [prev, endpoint]
          push_cast
          ring
        have hIndexNext : periodicIndex hf (prev + 2) =
            periodicIndex hf endpoint + 1 := by
          rw [show prev + 2 = endpoint + 1 by rw [← hEndpointEq]; ring,
            periodicIndex_eq_castHom hf (endpoint + 1), map_add, map_one,
            ← periodicIndex_eq_castHom hf endpoint]
        have hIndexNextNe : periodicIndex hf (prev + 2) ≠
            periodicIndex hf endpoint := by
          intro hEq
          have hOne : (1 : ZMod f) ≠ 0 := by
            rw [Ne, ZMod.one_eq_zero_iff]
            omega
          apply hOne
          calc
            1 = periodicIndex hf (prev + 2) -
                periodicIndex hf endpoint := by rw [hIndexNext]; ring
            _ = 0 := by rw [hEq]; ring
        have hNextNotT : prev + 2 ∉ T := by
          simp [T, periodicIndexSet, hIndexNextNe]
        have hNextNotMinus : prev + 2 ∉ JMinus := by
          simp [JMinus, Set.mem_symmDiff, hNextNotMem, hNextNotT]
        have hMinusBound : |pin.pinnedNiveauTwoCarry JMinus
            hMinusComplementary hJMinus (prev + 2)| ≤ 2 :=
          pin.pinnedNiveauTwoCarry_abs_le_two hp3 JMinus
            hMinusComplementary hJMinus (prev + 2)
        let epsilonTarget :=
          (Profile.niveauTwo
            (pin.niveauTwoTarget JMinus hMinusComplementary hJMinus)
            (pin.niveauTwoTarget_complementary JMinus hMinusComplementary
              hJMinus)).sign (prev + 2)
        have hEpsilonTarget : epsilonTarget = 1 ∨ epsilonTarget = -1 := by
          by_cases hmem : prev + 2 ∈
              pin.niveauTwoTarget JMinus hMinusComplementary hJMinus
          · right
            simp [epsilonTarget, Profile.sign, Profile.indicator,
              Profile.Contains, Profile.set, hmem]
          · left
            simp [epsilonTarget, Profile.sign, Profile.indicator,
              Profile.Contains, Profile.set, hmem]
        have hSourceSign :
            (Profile.niveauTwo JMinus hMinusComplementary).sign
              (prev + 2) = 1 := by
          simp [Profile.sign, Profile.indicator, Profile.Contains,
            Profile.set, hNextNotMinus]
        have hRaw := pin.pinnedNiveauTwoCarry_spec JMinus
          hMinusComplementary hJMinus (prev + 2)
        simp only [niveauTwoCarryInput] at hRaw
        rw [hSourceSign, show prev + 2 - 1 = prev + 1 by ring,
          hEndpointEq, hMinusNext] at hRaw
        have hEquation :
            epsilonTarget * (sigma'.periodicU hf (prev + 2) : Int) -
                (sigma.periodicU hf (prev + 2) : Int) +
                pin.pinnedNiveauTwoCarry JMinus hMinusComplementary hJMinus
                  (prev + 2) = 2 * (p : Int) := by
          dsimp only [epsilonTarget]
          linear_combination hRaw
        exact naNextCoordinate_not_omitted hp3
          (show 0 ≤ (sigma'.periodicU hf (prev + 2) : Int) by positivity)
          (show (sigma'.periodicU hf (prev + 2) : Int) ≤ p by
            simp only [PhantomWeight.periodicU]
            exact_mod_cast sigma'.u_le (periodicIndex hf (prev + 2)))
          (show 0 ≤ (sigma.periodicU hf (prev + 2) : Int) by positivity)
          (abs_le.mp hMinusBound).2 hEpsilonTarget hEquation
      have hPrevSucc : prev + 1 = endpoint := by
        simp only [prev, endpoint]
        push_cast
        ring
      have hFinal :=
        pin.niveauTwo_naFinalPinnedProfileExponentWitness_of_pinnedCarries
          hp3 hpOdd hEmpty prev valid J JMinus hComplementary
          hMinusComplementary hJ hJMinus
          (by simpa only [prev] using hJPrev)
          (by rw [hPrevSucc]; exact hJEndpoint)
          hJNext (by rw [hPrevSucc]; exact hJMinusEndpoint)
          (by rw [hPrevSucc]; exact hBaseNext)
          (by rw [hPrevSucc]; exact hMinusNext)
          (by rw [hPrevSucc]; exact huSource)
          (by rw [hPrevSucc]; exact huTarget)
      exact ⟨symmDiff (pin.niveauTwoTarget J hComplementary hJ)
          (periodicIndexSet hf {periodicIndex hf (prev + 1)}), hFinal.1,
        by simpa only [prev] using hFinal.2⟩

/-- The two hard-profile witnesses for case (N.a), the unchanged `nu` table
rows, and the common-determinant complement criterion imply support
containment.  The remaining direct case-(N.a) work is to instantiate the hard
witnesses from the pinned carries. -/
theorem na_nu_support_subset_of_profileExponentWitnesses
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hNoncritical : sigma' ≠ PhantomWeight.critical p f sigma'.t)
    (j : ZMod f) (valid : sigma.NuValid j)
    (hNiveauOne : ∀ (J : Set (ZMod f))
      (_hJ : Profile.niveauOne J ∈
        compatibleProfiles hp hf chars sigma sigma'),
      j ∈ J → j + 1 ∈ J →
        ∃ K : Set (ZMod f),
          profileLeftExponent hf (sigma.nu (by omega) hf j valid)
              (.niveauOne J) =
            profileLeftExponent hf sigma' (.niveauOne K))
    (hNiveauTwo : ∀ (J : Set (ZMod (2 * f)))
      (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
      (_hJ : Profile.niveauTwo J hComplementary ∈
        compatibleProfiles hp hf chars sigma sigma')
      (a : ZMod (2 * f)), periodicIndex hf a = j →
      a ∈ J → a + 1 ∈ J →
        ∃ (K : Set (ZMod (2 * f))) (hK : ∀ i, i ∈ K ↔ i + f ∉ K),
          profileLeftExponent hf (sigma.nu (by omega) hf j valid)
              (.niveauTwo J hComplementary) =
            profileLeftExponent hf sigma' (.niveauTwo K hK)) :
    semisimpleCharacterSet hp hf chars (sigma.nu (by omega) hf j valid) ⊆
      semisimpleCharacterSet hp hf chars sigma' := by
  classical
  have hOriginalLeft : leftExponentSet hf sigma ⊆
      leftExponentSet hf sigma' :=
    leftExponentSet_subset_of_semisimpleCharacterSet_subset_of_ne_critical
      hp3 hf chars sigma sigma' hsubset hNoncritical
  have hDetOriginal : determinantExponent hf sigma =
      determinantExponent hf sigma' :=
    determinantExponent_eq_of_semisimpleCharacterSet_subset hp hf chars
      sigma sigma' hsubset
  have hDetNu : determinantExponent hf (sigma.nu (by omega) hf j valid) =
      determinantExponent hf sigma' :=
    (determinantExponent_nu (by omega) hf sigma j valid).trans hDetOriginal
  apply semisimpleCharacterSet_subset_of_determinant_eq_of_left_subset hp hf
    chars (sigma.nu (by omega) hf j valid) sigma' hDetNu
  apply (leftExponentSet_subset_iff_complementary_choice_of_determinant_eq
    hp hf (sigma.nu (by omega) hf j valid) sigma' hDetNu).2
  intro profile
  cases profile with
  | niveauOne J =>
      by_cases hj : j ∈ J
      · by_cases hj1 : j + 1 ∈ J
        · let hJ := niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars
            sigma sigma' hsubset J
          obtain ⟨K, hK⟩ := hNiveauOne J hJ hj hj1
          exact Or.inl ⟨.niveauOne K, hK.symm⟩
        · left
          rw [profileLeftExponent_nu_niveauOne (by omega) hf sigma j valid
            J hj hj1]
          exact hOriginalLeft ⟨
            (Profile.niveauOne J).periodicSymmDiff hf {j + 1}, rfl⟩
      · by_cases hj1 : j + 1 ∈ J
        · right
          have hjCompl : j ∈ Jᶜ := by simpa
          have hj1Compl : j + 1 ∉ Jᶜ := by simpa
          rw [show (Profile.niveauOne J).compl = .niveauOne Jᶜ by rfl,
            profileLeftExponent_nu_niveauOne (by omega) hf sigma j valid Jᶜ
              hjCompl hj1Compl]
          exact hOriginalLeft ⟨
            (Profile.niveauOne Jᶜ).periodicSymmDiff hf {j + 1}, rfl⟩
        · right
          have hjCompl : j ∈ Jᶜ := by simpa
          have hj1Compl : j + 1 ∈ Jᶜ := by simpa
          let hJCompl := niveauOne_mem_compatibleProfiles_of_subset hp3 hf
            chars sigma sigma' hsubset Jᶜ
          obtain ⟨K, hK⟩ := hNiveauOne Jᶜ hJCompl hjCompl hj1Compl
          exact ⟨.niveauOne K, by
            simpa only [Profile.compl] using hK.symm⟩
  | niveauTwo J hJ =>
      let a0 : ZMod (2 * f) := shiftedFirstLift hf 0 j
      have ha0Index : periodicIndex hf a0 = j :=
        periodicIndex_shiftedFirstLift hf 0 j
      let a : ZMod (2 * f) := if a0 ∈ J then a0 else a0 + f
      have haIndex : periodicIndex hf a = j := by
        dsimp only [a]
        split_ifs with ha0
        · exact ha0Index
        · rw [periodicIndex_add_half, ha0Index]
      have ha : a ∈ J := by
        dsimp only [a]
        split_ifs with ha0
        · exact ha0
        · by_contra ha0f
          exact ha0 ((hJ a0).mpr ha0f)
      have hCompatible : Profile.niveauTwo J hJ ∈
          compatibleProfiles hp hf chars sigma sigma' :=
        mem_compatibleProfiles_of_subset_of_ne_critical hp3 hf chars sigma
          sigma' hsubset hNoncritical (.niveauTwo J hJ)
      by_cases ha1 : a + 1 ∈ J
      · obtain ⟨K, hK, hEq⟩ := hNiveauTwo J hJ hCompatible a haIndex ha ha1
        exact Or.inl ⟨.niveauTwo K hK, hEq.symm⟩
      · left
        have hEq := profileLeftExponent_nu_niveauTwo hp hf sigma a
          (by simpa only [haIndex] using valid) J hJ ha ha1
        have hEq' : profileLeftExponent hf (sigma.nu (by omega) hf j valid)
              (.niveauTwo J hJ) =
            profileLeftExponent hf sigma
              ((Profile.niveauTwo J hJ).periodicSymmDiff hf
                {periodicIndex hf (a + 1)}) := by
          simpa only [haIndex] using hEq
        rw [hEq']
        exact hOriginalLeft ⟨
          (Profile.niveauTwo J hJ).periodicSymmDiff hf
            {periodicIndex hf (a + 1)}, rfl⟩

/-- Proposition `prop:Na`: a negative empty-profile carry string beginning
after a zero carry and ending before the first strictly `p`-bounded positive
source coordinate gives support containment after applying `nu` at its last
zero source coordinate. -/
-- KLSposet.Pinning.na_nu_support_subset formalizes \label{prop:Na} in poset.tex.
theorem na_nu_support_subset
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hpOdd : Odd p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (start : ZMod f)
    (hBaseStart : pin.pinnedNiveauOneCarry ∅
      (niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
        hsubset ∅) start = 0)
    (hBaseNegative : ∀ k, 1 ≤ k → k ≤ length + 1 →
      pin.pinnedNiveauOneCarry ∅
        (niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
          hsubset ∅) (start + (k : ZMod f)) < 0)
    (hBaseNextNonpositive : pin.pinnedNiveauOneCarry ∅
      (niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
        hsubset ∅) (start + (length + 2 : Nat)) ≤ 0)
    (hSourceZero : ∀ i, i ≤ length →
      sigma.u (start + (i + 1 : Nat)) = 0)
    (huEndpointPositive : 0 < sigma.u (start + (length + 2 : Nat)))
    (huEndpointStrict : sigma.u (start + (length + 2 : Nat)) < p) :
    semisimpleCharacterSet hp hf chars
        (sigma.nu (by omega) hf (start + (length + 1 : Nat)) (by
          exact hSourceZero length (by omega))) ⊆
      semisimpleCharacterSet hp hf chars sigma' := by
  classical
  let hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma' :=
    niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
      hsubset ∅
  let prev : ZMod f := start + (length + 1 : Nat)
  let endpoint : ZMod f := start + (length + 2 : Nat)
  let valid : sigma.NuValid prev := by
    simpa only [prev] using hSourceZero length (by omega)
  change semisimpleCharacterSet hp hf chars
      (sigma.nu (by omega) hf prev valid) ⊆
    semisimpleCharacterSet hp hf chars sigma'
  have hNotExceptional : ¬ ExceptionalCarryPair sigma sigma' := by
    intro hExceptional
    rcases hExceptional with ⟨rfl, huAll, huAll', ht⟩
    exact (exceptionalSemisimpleCharacterSets_incomparable hf chars sigma
      sigma' huAll huAll' ht).1 hsubset
  have hBaseBound : ∀ i,
      |pin.pinnedNiveauOneCarry ∅ hEmpty i| ≤ 2 :=
    (pin.pinnedNiveauOneCarry_bound_or_exception hp3 ∅ hEmpty).resolve_right
      hNotExceptional
  have hBaseNonzero : ∀ k, 1 ≤ k → k ≤ length + 1 →
      pin.pinnedNiveauOneCarry ∅ hEmpty (start + (k : ZMod f)) ≠ 0 := by
    intro k hkLower hkUpper
    have hNegative := hBaseNegative k hkLower hkUpper
    simpa only [hEmpty] using ne_of_lt hNegative
  have hBaseTerminal :
      pin.pinnedNiveauOneCarry ∅ hEmpty
          (start + (length + 1 : Nat)) = -1 ∨
        pin.pinnedNiveauOneCarry ∅ hEmpty
          (start + (length + 1 : Nat)) = -2 := by
    have hNegative : pin.pinnedNiveauOneCarry ∅ hEmpty
        (start + (length + 1 : Nat)) < 0 := by
      simpa only [hEmpty] using
        hBaseNegative (length + 1) (by omega) (by omega)
    have hBound := abs_le.mp (hBaseBound (start + (length + 1 : Nat)))
    omega
  have hLength : length + 1 < f :=
    naNegativeString_length_lt_period hf start
      (pin.pinnedNiveauOneCarry ∅ hEmpty)
      (by simpa only [hEmpty] using hBaseStart) hBaseNonzero
  have hNoncritical : sigma' ≠ PhantomWeight.critical p f sigma'.t :=
    pin.zero_source_and_zero_emptyCarry_target_not_critical hp3 hsubset
      hEmpty (start + 1) start
      (by simpa using hSourceZero 0 (by omega))
      (by simpa only [hEmpty] using hBaseStart) sigma'.t
  apply na_nu_support_subset_of_profileExponentWitnesses hp3 hsubset
    hNoncritical prev valid
  · intro J hJ hJPrev hJEndpoint
    apply pin.niveauOne_naPinnedProfileExponentWitness hp3 hpOdd hsubset
      hNoncritical hNotExceptional hEmpty start hLength
      (by simpa only [hEmpty] using hBaseStart) hBaseNonzero hBaseTerminal
      (by simpa only [hEmpty, endpoint] using hBaseNextNonpositive)
      hSourceZero huEndpointPositive huEndpointStrict valid J hJ
      (by simpa only [prev] using hJPrev)
    have hPrevSucc : prev + 1 = endpoint := by
      simp only [prev, endpoint]
      push_cast
      ring
    change endpoint ∈ J
    rw [← hPrevSucc]
    exact hJEndpoint
  · intro J hComplementary hJ a haIndex ha hJEndpoint
    let startLift : ZMod (2 * f) := a - (length + 1 : Nat)
    have hPeriodic (k : Nat) :
        periodicIndex hf (startLift + (k : ZMod (2 * f))) =
          start + (k : ZMod f) := by
      rw [periodicIndex_eq_castHom hf
        (startLift + (k : ZMod (2 * f))), map_add, map_natCast]
      dsimp only [startLift]
      rw [map_sub, map_natCast, ← periodicIndex_eq_castHom hf a, haIndex]
      simp only [prev]
      push_cast
      ring
    have hLiftPrev : startLift + (length + 1 : Nat) = a := by
      dsimp only [startLift]
      ring
    have hLiftEndpoint : startLift + (length + 2 : Nat) = a + 1 := by
      dsimp only [startLift]
      push_cast
      ring
    have hWitness := pin.niveauTwo_naPinnedProfileExponentWitness hp3 hpOdd
      hsubset hNoncritical hNotExceptional hEmpty startLift hLength
      (by
        have hIndexStart : periodicIndex hf startLift = start := by
          simpa using hPeriodic 0
        rw [hIndexStart]
        simpa only [hEmpty] using hBaseStart)
      (by
        intro k hkLower hkUpper
        rw [hPeriodic]
        exact hBaseNonzero k hkLower hkUpper)
      (by simpa only [hPeriodic] using hBaseTerminal)
      (by rw [hPeriodic]; simpa only [hEmpty] using hBaseNextNonpositive)
      (by
        intro i hi
        simp only [PhantomWeight.periodicU, hPeriodic]
        exact hSourceZero i hi)
      (by
        simp only [PhantomWeight.periodicU, hPeriodic]
        exact huEndpointPositive)
      (by
        simp only [PhantomWeight.periodicU, hPeriodic]
        exact huEndpointStrict)
      (by simpa only [hPeriodic] using valid) J hComplementary hJ
      (by rw [hLiftPrev]; exact ha)
      (by rw [hLiftEndpoint]; exact hJEndpoint)
    simpa only [hPeriodic] using hWitness

/-- The final sentence of `prop:Na`: under a minimal pinning, the named
case-(N.a) negative boundary supplies a finite zero-source string ending at a
positive coordinate.  Minimality excludes endpoint value `p`, so the general
case-(N.a) containment theorem applies at the last zero coordinate. -/
-- KLSposet.Pinning.na_nu_support_subset_of_minimalNegativeBoundaryReachesPositive formalizes \label{prop:Na} in poset.tex.
theorem na_nu_support_subset_of_minimalNegativeBoundaryReachesPositive
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hpOdd : Odd p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hMinimal : pin.IsMinimal hEmpty)
    (_hCase : CarrySixCase (pin.pinnedNiveauOneCarry ∅ hEmpty) sigma.u)
    (hAllNonpositive : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i ≤ 0)
    (j : ZMod f)
    (hPrev : pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) = 0)
    (hCurrent : pin.pinnedNiveauOneCarry ∅ hEmpty j < 0)
    (hString : NegativeStringToPositive
      (pin.pinnedNiveauOneCarry ∅ hEmpty) sigma.u j) :
    ∃ (length : Nat) (hZero : sigma.u (j + (length : ZMod f)) = 0),
      semisimpleCharacterSet hp hf chars
          (sigma.nu (by omega) hf (j + (length : ZMod f)) hZero) ⊆
        semisimpleCharacterSet hp hf chars sigma' := by
  rcases hString with ⟨length, hInterval, hEndpointPositive⟩
  let start : ZMod f := j - 1
  have hIndex (k : Nat) : start + (k + 1 : Nat) = j + (k : ZMod f) := by
    dsimp only [start]
    push_cast
    ring
  have hOperationIndex : start + (length + 1 : Nat) =
      j + (length : ZMod f) := hIndex length
  have hEndpointIndex : start + (length + 2 : Nat) =
      j + (length + 1 : Nat) := by
    simpa only [Nat.add_assoc] using hIndex (length + 1)
  have hZeroLength : sigma.u (j + (length : ZMod f)) = 0 :=
    (hInterval length (by omega)).2
  have hEndpointCoord : j + (length : ZMod f) + 1 =
      j + (length + 1 : Nat) := by
    push_cast
    ring
  have hBaseNonzero : ∀ k, 1 ≤ k → k ≤ length + 1 →
      pin.pinnedNiveauOneCarry ∅ hEmpty
        (start + (k : ZMod f)) ≠ 0 := by
    intro k hkLower hkUpper
    by_cases hkOne : k = 1
    · subst k
      simpa [start] using ne_of_lt hCurrent
    let n := k - 1
    have hkEq : k = n + 1 := by
      dsimp only [n]
      omega
    have hnUpper : n ≤ length := by
      dsimp only [n]
      omega
    rw [hkEq]
    have hNegative := (hInterval n hnUpper).1
    rw [show start + ((n + 1 : Nat) : ZMod f) =
        j + (n : ZMod f) by simpa using hIndex n]
    exact ne_of_lt hNegative
  have hEndpointStrict : sigma.u (j + (length + 1 : Nat)) < p := by
    have hUpper := sigma.u_le (j + (length + 1 : Nat))
    have hNotP : sigma.u (j + (length + 1 : Nat)) ≠ p := by
      intro hP
      have hNoInvertibleNu :=
        (pin.emptyCarry_minimal_reductions hp3 hsubset hEmpty hMinimal).2.2.2.2
      have hTerminalNegative := (hInterval length (by omega)).1
      exact (hNoInvertibleNu (j + (length : ZMod f)) hZeroLength
        (by rw [hEndpointCoord]; exact hP)) hTerminalNegative
    omega
  have hSupport := pin.na_nu_support_subset hp3 hpOdd hsubset start
    (by simpa only [start] using hPrev)
    (by
      intro k hkLower hkUpper
      exact lt_of_le_of_ne (hAllNonpositive (start + (k : ZMod f)))
        (hBaseNonzero k hkLower hkUpper))
    (by rw [hEndpointIndex]; exact hAllNonpositive _)
    (by
      intro i hi
      rw [hIndex]
      exact (hInterval i hi).2)
    (by
      rw [hEndpointIndex]
      simpa only [Nat.cast_add, Nat.cast_one] using hEndpointPositive)
    (by rw [hEndpointIndex]; exact hEndpointStrict)
  exact ⟨length, hZeroLength, by
    simpa only [hOperationIndex] using hSupport⟩

/-- The paired-carry propagation at the heart of `lem:Nb-zero-string`, on a
lifted interval and for a niveau-two profile which contains its initial index
and no later index through the successor of the terminal zero carry.  Starting
from opposite carries `-1` and `1`, the paired sum remains zero.  A positive
source coordinate is impossible at an interior negative carry by the paired
sign bound, and is impossible at the terminal zero carry by the equation at
its successor. -/
theorem niveauTwo_nbZeroString_of_separatingProfile
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (a : ZMod (2 * f))
    (hBaseAt : pin.baseCarryAt hEmpty (.niveauTwo J hComplementary) a = -1)
    (hProfileAt :
      pin.sameNiveauCarry (.niveauTwo J hComplementary) hJ a = 1)
    (hBaseNegative : ∀ k, k < length →
      pin.baseCarryAt hEmpty (.niveauTwo J hComplementary)
        (a + (k : ZMod (2 * f))) < 0)
    (hBaseEnd : pin.baseCarryAt hEmpty (.niveauTwo J hComplementary)
      (a + (length : ZMod (2 * f))) = 0)
    (hLaterNotMem : ∀ k, 1 ≤ k → k ≤ length + 1 →
      a + (k : ZMod (2 * f)) ∉ J) :
    ∀ k, 1 ≤ k → k ≤ length →
      sigma.periodicU hf (a + (k : ZMod (2 * f))) = 0 := by
  let P : Profile f := .niveauTwo J hComplementary
  have hBounds :=
    (pin.pairedCarry_bounds_or_exception hp3 hEmpty P hJ).resolve_right
      hNotExceptional
  have hProfileBound :=
    pin.pinnedNiveauTwoCarry_abs_le_two hp3 J hComplementary hJ
  have hBaseAtP : pin.baseCarryAt hEmpty P a = -1 := by
    simpa only [P] using hBaseAt
  have hProfileAtP : pin.sameNiveauCarry P hJ a = 1 := by
    simpa only [P] using hProfileAt
  have hSumAt : pin.pairedCarrySum hEmpty P hJ a = 0 := by
    have hDouble := pin.two_mul_pairedCarrySum hEmpty P hJ a
    rw [hProfileAtP, hBaseAtP] at hDouble
    omega
  have hDifferenceAt : pin.pairedCarryDifference hEmpty P hJ a = 1 := by
    have hDouble := pin.two_mul_pairedCarryDifference hEmpty P hJ a
    rw [hProfileAtP, hBaseAtP] at hDouble
    omega
  have hPred (k : Nat) :
      a + ((k + 1 : Nat) : ZMod (2 * f)) - 1 =
        a + (k : ZMod (2 * f)) := by
    push_cast
    ring
  have hPropagation : ∀ k, k ≤ length → 1 ≤ k →
      sigma.periodicU hf (a + (k : ZMod (2 * f))) = 0 ∧
        pin.pairedCarrySum hEmpty P hJ
          (a + (k : ZMod (2 * f))) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hkUpper hkPositive
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        have hnUpper : n < length := by omega
        have hPrevSum : pin.pairedCarrySum hEmpty P hJ
            (a + (n : ZMod (2 * f))) = 0 := by
          by_cases hnZero : n = 0
          · subst n
            simpa only [Nat.cast_zero, add_zero] using hSumAt
          · exact (ih n (by omega) (by omega) (by omega)).2
        have hPrevNegative : pin.baseCarryAt hEmpty P
            (a + (n : ZMod (2 * f))) < 0 := by
          simpa only [P] using hBaseNegative n hnUpper
        have hPrevDifferencePositive :
            0 < pin.pairedCarryDifference hEmpty P hJ
              (a + (n : ZMod (2 * f))) := by
          have hDoubleSum := pin.two_mul_pairedCarrySum hEmpty P hJ
            (a + (n : ZMod (2 * f)))
          have hDoubleDifference := pin.two_mul_pairedCarryDifference hEmpty P hJ
            (a + (n : ZMod (2 * f)))
          omega
        have hNotMem := hLaterNotMem (n + 1) (by omega) (by omega)
        rcases (pin.niveauTwoPairedCarryAlternative_normalized hEmpty J
            hComplementary hJ
            (a + ((n + 1 : Nat) : ZMod (2 * f)))).2 hNotMem with
          hSum | hDifference
        · rw [hPred n, hPrevSum] at hSum
          have hSourceEq :
              (sigma.periodicU hf
                  (a + ((n + 1 : Nat) : ZMod (2 * f))) : Int) =
                pin.pairedCarrySum hEmpty P hJ
                  (a + ((n + 1 : Nat) : ZMod (2 * f))) := by
            simpa only [P, mul_zero, zero_sub, neg_inj] using hSum
          by_cases hTerminal : n + 1 = length
          · have hBaseZero : pin.baseCarryAt hEmpty P
                (a + ((n + 1 : Nat) : ZMod (2 * f))) = 0 := by
              simpa only [P, hTerminal] using hBaseEnd
            subst length
            have hSourceZero : sigma.periodicU hf
                (a + ((n + 1 : Nat) : ZMod (2 * f))) = 0 := by
              by_contra hSourceNe
              have hSourcePositive :
                  0 < sigma.periodicU hf
                    (a + ((n + 1 : Nat) : ZMod (2 * f))) :=
                Nat.pos_of_ne_zero hSourceNe
              have hDoubleSum := pin.two_mul_pairedCarrySum hEmpty P hJ
                (a + ((n + 1 : Nat) : ZMod (2 * f)))
              have hDoubleDifference := pin.two_mul_pairedCarryDifference hEmpty P hJ
                (a + ((n + 1 : Nat) : ZMod (2 * f)))
              have hProfileCarryBound :
                  |pin.sameNiveauCarry P hJ
                      (a + ((n + 1 : Nat) : ZMod (2 * f)))| ≤ 2 := by
                simpa only [P, sameNiveauCarry] using
                  hProfileBound (a + ((n + 1 : Nat) : ZMod (2 * f)))
              rcases abs_le.mp hProfileCarryBound with
                ⟨hProfileCarryLower, hProfileCarryUpper⟩
              have hSourcePositiveInt : (0 : Int) <
                  sigma.periodicU hf
                    (a + ((n + 1 : Nat) : ZMod (2 * f))) := by
                exact_mod_cast hSourcePositive
              have hSumPositive : 0 < pin.pairedCarrySum hEmpty P hJ
                  (a + ((n + 1 : Nat) : ZMod (2 * f))) := by
                omega
              have hSumEq : pin.pairedCarrySum hEmpty P hJ
                  (a + ((n + 1 : Nat) : ZMod (2 * f))) = 1 := by
                omega
              have hDifferenceEq : pin.pairedCarryDifference hEmpty P hJ
                  (a + ((n + 1 : Nat) : ZMod (2 * f))) = 1 := by
                omega
              have hNextNotMem := hLaterNotMem (n + 1 + 1)
                (by omega) (by omega)
              rcases (pin.niveauTwoPairedCarryAlternative_normalized hEmpty J
                  hComplementary hJ
                  (a + ((n + 1 + 1 : Nat) : ZMod (2 * f)))).2
                  hNextNotMem with hNextSum | hNextDifference
              · have hNextSum' :
                    -(sigma.periodicU hf
                        (a + ((n + 1 + 1 : Nat) : ZMod (2 * f))) : Int) =
                      (p : Int) * pin.pairedCarrySum hEmpty P hJ
                          (a + ((n + 1 + 1 : Nat) : ZMod (2 * f)) - 1) -
                        pin.pairedCarrySum hEmpty P hJ
                          (a + ((n + 1 + 1 : Nat) : ZMod (2 * f))) := by
                    simpa only [P] using hNextSum
                rw [hPred (n + 1), hSumEq] at hNextSum'
                have hNextSumBound :=
                  hBounds.1 (a + ((n + 1 + 1 : Nat) : ZMod (2 * f)))
                rcases abs_le.mp hNextSumBound with
                  ⟨hNextSumLower, hNextSumUpper⟩
                have hNextSourceNonnegative : (0 : Int) ≤
                    sigma.periodicU hf
                      (a + ((n + 1 + 1 : Nat) : ZMod (2 * f))) := by
                  positivity
                omega
              · have hNextDifference' :
                    (p : Int) * pin.pairedCarryDifference hEmpty P hJ
                        (a + ((n + 1 + 1 : Nat) : ZMod (2 * f)) - 1) =
                      pin.pairedCarryDifference hEmpty P hJ
                        (a + ((n + 1 + 1 : Nat) : ZMod (2 * f))) := by
                    simpa only [P] using hNextDifference
                rw [hPred (n + 1), hDifferenceEq] at hNextDifference'
                have hNextDifferenceBound :=
                  hBounds.2 (a + ((n + 1 + 1 : Nat) : ZMod (2 * f)))
                rcases abs_le.mp hNextDifferenceBound with
                  ⟨hNextDifferenceLower, hNextDifferenceUpper⟩
                omega
            have hSourceZeroInt :
                (sigma.periodicU hf
                  (a + ((n + 1 : Nat) : ZMod (2 * f))) : Int) = 0 := by
              exact_mod_cast hSourceZero
            rw [hSourceZeroInt] at hSourceEq
            exact ⟨hSourceZero, hSourceEq.symm⟩
          · have hCurrentNegative : pin.baseCarryAt hEmpty P
                (a + ((n + 1 : Nat) : ZMod (2 * f))) < 0 := by
              simpa only [P] using hBaseNegative (n + 1) (by omega)
            have hSigns := pin.pairedCarry_sign_of_base_negative_of_not_exception
              hp3 hNotExceptional hEmpty P hJ
              (a + ((n + 1 : Nat) : ZMod (2 * f))) hCurrentNegative
            have hSourceZero : sigma.periodicU hf
                (a + ((n + 1 : Nat) : ZMod (2 * f))) = 0 := by
              have hSourceNonnegative : (0 : Int) ≤
                  sigma.periodicU hf
                    (a + ((n + 1 : Nat) : ZMod (2 * f))) := by
                positivity
              have hSourceZeroInt :
                  (sigma.periodicU hf
                    (a + ((n + 1 : Nat) : ZMod (2 * f))) : Int) = 0 := by
                omega
              exact_mod_cast hSourceZeroInt
            have hSourceZeroInt :
                (sigma.periodicU hf
                  (a + ((n + 1 : Nat) : ZMod (2 * f))) : Int) = 0 := by
              exact_mod_cast hSourceZero
            rw [hSourceZeroInt] at hSourceEq
            exact ⟨hSourceZero, hSourceEq.symm⟩
        · have hDifference' :
              (p : Int) * pin.pairedCarryDifference hEmpty P hJ
                  (a + ((n + 1 : Nat) : ZMod (2 * f)) - 1) =
                pin.pairedCarryDifference hEmpty P hJ
                  (a + ((n + 1 : Nat) : ZMod (2 * f))) := by
            simpa only [P] using hDifference
          rw [hPred n] at hDifference'
          have hCurrentDifferenceBound :=
            hBounds.2 (a + ((n + 1 : Nat) : ZMod (2 * f)))
          rcases abs_le.mp hCurrentDifferenceBound with
            ⟨hCurrentDifferenceLower, hCurrentDifferenceUpper⟩
          nlinarith
  intro k hkPositive hkUpper
  exact (hPropagation k hkUpper hkPositive).1

/-- Lemma `lem:Nb-zero-string`: after a zero-to-negative empty-carry
boundary with positive current source coordinate and zero successor source
coordinate, every source coordinate through the first later zero carry
vanishes.  The shifted niveau-two profile used in the proof contains the
boundary index and omits the remainder of the following half-cycle, so the
same argument also covers the cyclic wraparound endpoint. -/
-- KLSposet.Pinning.nb_zero_string formalizes \label{lem:Nb-zero-string} in poset.tex.
theorem nb_zero_string
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hpOdd : Odd p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (j : ZMod f)
    (hPrev : pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) = 0)
    (hCurrent : pin.pinnedNiveauOneCarry ∅ hEmpty j < 0)
    (hAllNonpositive : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i ≤ 0)
    (huCurrent : 0 < sigma.u j) (huNext : sigma.u (j + 1) = 0)
    (hBaseNegative : ∀ k, k < length →
      pin.pinnedNiveauOneCarry ∅ hEmpty (j + (k : ZMod f)) < 0)
    (hBaseEnd : pin.pinnedNiveauOneCarry ∅ hEmpty
      (j + (length : ZMod f)) = 0) :
    ∀ k, 1 ≤ k → k ≤ length →
      sigma.u (j + (k : ZMod f)) = 0 := by
  classical
  letI : NeZero f := ⟨by omega⟩
  letI : NeZero (2 * f) := ⟨by omega⟩
  have hNotExceptional : ¬ ExceptionalCarryPair sigma sigma' := by
    intro hExceptional
    rcases hExceptional with ⟨rfl, hu, hu', ht⟩
    exact (exceptionalSemisimpleCharacterSets_incomparable hf chars sigma
      sigma' hu hu' ht).1 hsubset
  have hBaseBound : ∀ i,
      |pin.pinnedNiveauOneCarry ∅ hEmpty i| ≤ 2 :=
    (pin.pinnedNiveauOneCarry_bound_or_exception hp3 ∅ hEmpty).resolve_right
      hNotExceptional
  have hCurrentEq : pin.pinnedNiveauOneCarry ∅ hEmpty j = -1 := by
    let xCurrent := pin.pinnedNiveauOneCarry ∅ hEmpty j
    let xNext := pin.pinnedNiveauOneCarry ∅ hEmpty (j + 1)
    let y := niveauOneCarryInput sigma sigma' ∅
      (pin.niveauOneTarget ∅ hEmpty) (j + 1)
    change xCurrent = -1
    change xCurrent < 0 at hCurrent
    have hEquation : y = (p : Int) * xCurrent - xNext := by
      have hSpec := pin.pinnedNiveauOneCarry_spec ∅ hEmpty (j + 1)
      rw [show j + 1 - 1 = j by ring] at hSpec
      simpa only [y, xCurrent, xNext] using hSpec
    have hInputBound : |y| ≤ (p : Int) := by
      have huTargetUpper : (sigma'.u (j + 1) : Int) ≤ (p : Int) := by
        exact_mod_cast sigma'.u_le (j + 1)
      have huTargetNonnegative : (0 : Int) ≤ sigma'.u (j + 1) := by
        positivity
      dsimp only [y, niveauOneCarryInput]
      rw [huNext]
      simp only [Nat.cast_zero, mul_zero, sub_zero, abs_mul,
        Profile.abs_sign, one_mul, abs_of_nonneg huTargetNonnegative]
      exact huTargetUpper
    rw [hEquation] at hInputBound
    have hCurrentBound : |xCurrent| ≤ 2 := by
      simpa only [xCurrent] using hBaseBound j
    have hNextBound : |xNext| ≤ 2 := by
      simpa only [xNext] using hBaseBound (j + 1)
    rcases abs_le.mp hCurrentBound with ⟨hCurrentLower, hCurrentUpper⟩
    rcases abs_le.mp hNextBound with ⟨hNextLower, hNextUpper⟩
    rw [abs_le] at hInputBound
    rcases hInputBound with ⟨hInputLower, hInputUpper⟩
    interval_cases xCurrent <;> interval_cases xNext <;> omega
  have huCurrentStrict : sigma.u j < p := by
    have hUpper :=
      (pin.negativeBoundary_emptyCarry_coordinate hEmpty j hPrev hCurrent).2.2
    rw [hCurrentEq] at hUpper
    exact_mod_cast (show (sigma.u j : Int) < p by omega)
  have hTargetCurrent : (sigma'.u j : Int) = (sigma.u j : Int) + 1 := by
    have hCoordinate :=
      (pin.negativeBoundary_emptyCarry_coordinate hEmpty j hPrev hCurrent).2.1
    rw [hCurrentEq] at hCoordinate
    omega
  have hLength : length < f := by
    by_contra hLengthNot
    have hfLe : f ≤ length := Nat.le_of_not_gt hLengthNot
    let k := length - f
    have hk : k < length := by
      dsimp only [k]
      omega
    have hSplit : length = k + f := by
      dsimp only [k]
      omega
    have hIndex : j + (k : ZMod f) = j + (length : ZMod f) := by
      conv_rhs => rw [hSplit]
      push_cast
      simp
    have hNegative := hBaseNegative k hk
    rw [hIndex, hBaseEnd] at hNegative
    omega
  let a : ZMod (2 * f) := shiftedFirstLift hf 0 j
  have hPeriodicAt : periodicIndex hf a = j := by
    simpa only [a] using periodicIndex_shiftedFirstLift hf 0 j
  have hPeriodic (k : Nat) :
      periodicIndex hf (a + (k : ZMod (2 * f))) =
        j + (k : ZMod f) := by
    rw [periodicIndex_eq_castHom hf
      (a + (k : ZMod (2 * f))), map_add, map_natCast,
      ← periodicIndex_eq_castHom hf a, hPeriodicAt]
  let J : Set (ZMod (2 * f)) := shiftedNiveauTwoSet hf {j} a
  let hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J :=
    shiftedNiveauTwoSet_complementary hf {j} a
  have ha : a ∈ J := by
    rw [show J = shiftedNiveauTwoSet hf {j} a by rfl,
      mem_shiftedNiveauTwoSet]
    have hfPositive : 0 < f := by omega
    simp [hPeriodicAt, hfPositive]
  have hLaterNotMem : ∀ k, 1 ≤ k → k ≤ length + 1 →
      a + (k : ZMod (2 * f)) ∉ J := by
    intro k hkPositive hkUpper
    have hkUpperF : k ≤ f := by omega
    have hkTwoF : k < 2 * f := by omega
    rw [show J = shiftedNiveauTwoSet hf {j} a by rfl,
      mem_shiftedNiveauTwoSet]
    have hSub : a + (k : ZMod (2 * f)) - a =
        (k : ZMod (2 * f)) := by ring
    rw [hSub, ZMod.val_natCast_of_lt hkTwoF]
    by_cases hkF : k < f
    · rw [if_pos hkF]
      simp only [Set.mem_singleton_iff, hPeriodic]
      intro hEq
      have hEq' : j + (k : ZMod f) = j + 0 := by simpa using hEq
      have hCast : (k : ZMod f) = 0 := add_left_cancel hEq'
      have hVal := congrArg ZMod.val hCast
      simp only [ZMod.val_natCast_of_lt hkF, ZMod.val_zero] at hVal
      omega
    · have hkEq : k = f := by omega
      subst k
      rw [if_neg (by omega : ¬ f < f)]
      simp only [Set.mem_singleton_iff, hPeriodic]
      simp
  have hNoncritical : sigma' ≠ PhantomWeight.critical p f sigma'.t :=
    pin.zero_source_and_zero_emptyCarry_target_not_critical hp3 hsubset
      hEmpty (j + 1) (j - 1) huNext hPrev sigma'.t
  have hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma' :=
    mem_compatibleProfiles_of_subset_of_ne_critical hp3 hf chars sigma
      sigma' hsubset hNoncritical (.niveauTwo J hComplementary)
  have hBaseAt : pin.baseCarryAt hEmpty
      (.niveauTwo J hComplementary) a = -1 := by
    simp only [baseCarryAt, hPeriodicAt, hCurrentEq]
  have hProfileAt : pin.sameNiveauCarry
      (.niveauTwo J hComplementary) hJ a = 1 := by
    let P : Profile f := .niveauTwo J hComplementary
    let xPrev := pin.sameNiveauCarry P hJ (a - 1)
    let xAt := pin.sameNiveauCarry P hJ a
    let epsilon := (Profile.niveauTwo
      (pin.niveauTwoTarget J hComplementary hJ)
      (pin.niveauTwoTarget_complementary J hComplementary hJ)).sign a
    change xAt = 1
    have hPrevBound : |xPrev| ≤ 2 := by
      simpa only [P, sameNiveauCarry, xPrev] using
        pin.pinnedNiveauTwoCarry_abs_le_two hp3 J hComplementary hJ (a - 1)
    have hAtBound : |xAt| ≤ 2 := by
      simpa only [P, sameNiveauCarry, xAt] using
        pin.pinnedNiveauTwoCarry_abs_le_two hp3 J hComplementary hJ a
    have hParity := pin.pairedCarry_difference_even hEmpty P hJ a
    have hParity' : ∃ z, xAt - (-1) = z + z := by
      simpa only [P, xAt, hBaseAt] using hParity
    have hSourceSign : P.sign a = -1 := by
      exact (Profile.sign_eq_neg_one_iff P a).2 ha
    have hEquationRaw := pin.pinnedNiveauTwoCarry_spec J hComplementary hJ a
    have hEquation : epsilon * ((sigma.u j : Int) + 1) +
          (sigma.u j : Int) = (p : Int) * xPrev - xAt := by
      simp only [niveauTwoCarryInput] at hEquationRaw
      rw [hSourceSign] at hEquationRaw
      simp only [P, xPrev, xAt, epsilon]
      rw [show a - 1 = a - 1 by rfl]
      rw [PhantomWeight.periodicU, hPeriodicAt,
        PhantomWeight.periodicU, hPeriodicAt] at hEquationRaw
      rw [hTargetCurrent] at hEquationRaw
      norm_num at hEquationRaw
      exact hEquationRaw
    have hEpsilon : epsilon = 1 ∨ epsilon = -1 := by
      by_cases hmem : a ∈ pin.niveauTwoTarget J hComplementary hJ
      · right
        simp [epsilon, Profile.sign, Profile.indicator, Profile.Contains,
          Profile.set, hmem]
      · left
        simp [epsilon, Profile.sign, Profile.indicator, Profile.Contains,
          Profile.set, hmem]
    rcases hpOdd with ⟨n, hn⟩
    rcases abs_le.mp hPrevBound with ⟨hPrevLower, hPrevUpper⟩
    rcases abs_le.mp hAtBound with ⟨hAtLower, hAtUpper⟩
    rcases hParity' with ⟨z, hz⟩
    rcases hEpsilon with hEpsilon | hEpsilon
    · rw [hEpsilon] at hEquation
      interval_cases xPrev <;> interval_cases xAt <;>
        norm_num at hEquation <;> omega
    · rw [hEpsilon] at hEquation
      interval_cases xPrev <;> interval_cases xAt <;>
        norm_num at hEquation <;> omega
  have hLifted := pin.niveauTwo_nbZeroString_of_separatingProfile hp3
    hNotExceptional hEmpty J hComplementary hJ a hBaseAt hProfileAt
    (by
      intro k hk
      simp only [baseCarryAt, hPeriodic]
      exact hBaseNegative k hk)
    (by simp only [baseCarryAt, hPeriodic, hBaseEnd]) hLaterNotMem
  intro k hkPositive hkUpper
  have hZero := hLifted k hkPositive hkUpper
  simpa only [PhantomWeight.periodicU, hPeriodic] using hZero

/-- At a zero-to-negative boundary of a nonpositive cyclic integer sequence,
there is a least later zero.  Its natural distance is positive and shorter
than the period, and every intervening value is strictly negative. -/
theorem nbFirstZeroAfterNegativeBoundary
    {f : Nat} (hf : 2 ≤ f) (x : ZMod f → Int) (j : ZMod f)
    (hPrev : x (j - 1) = 0) (hCurrent : x j < 0)
    (hAllNonpositive : ∀ i, x i ≤ 0) :
    ∃ length : Nat,
      1 ≤ length ∧ length < f ∧
        (∀ k : Nat, k < length → x (j + (k : ZMod f)) < 0) ∧
        x (j + (length : ZMod f)) = 0 ∧
        ∀ k : Nat, x (j + (k : ZMod f)) = 0 → length ≤ k := by
  classical
  letI : NeZero f := ⟨by omega⟩
  have hLastCast : ((f - 1 : Nat) : ZMod f) = -1 := by
    have hfSplit : f = (f - 1) + 1 := by omega
    have hCast := congrArg (fun n : Nat => (n : ZMod f)) hfSplit
    simp only [Nat.cast_add, Nat.cast_one] at hCast
    calc
      ((f - 1 : Nat) : ZMod f) = (f : ZMod f) - 1 := by
        rw [hCast]
        ring
      _ = 0 - 1 := by rw [ZMod.natCast_self]
      _ = -1 := by ring
  let ZeroAt : Nat → Prop := fun k => x (j + (k : ZMod f)) = 0
  have hExists : ∃ k : Nat, ZeroAt k := by
    refine ⟨f - 1, ?_⟩
    simpa only [ZeroAt, hLastCast, sub_eq_add_neg] using hPrev
  let length := Nat.find hExists
  have hEnd : x (j + (length : ZMod f)) = 0 := by
    simpa only [length, ZeroAt] using Nat.find_spec hExists
  have hPositive : 1 ≤ length := by
    by_contra hnot
    have hLengthZero : length = 0 := by omega
    rw [hLengthZero] at hEnd
    have hCurrentZero : x j = 0 := by simpa using hEnd
    omega
  have hLength : length < f := by
    have hFindLe : length ≤ f - 1 := by
      simpa only [length] using
        (Nat.find_min' hExists (show ZeroAt (f - 1) by
          simpa only [ZeroAt, hLastCast, sub_eq_add_neg] using hPrev))
    omega
  have hNegative : ∀ k : Nat, k < length →
      x (j + (k : ZMod f)) < 0 := by
    intro k hk
    have hNonpositive := hAllNonpositive (j + (k : ZMod f))
    have hNonzero : x (j + (k : ZMod f)) ≠ 0 := by
      intro hZero
      have hFindLe : length ≤ k := by
        simpa only [length] using
          (Nat.find_min' hExists (show ZeroAt k by
            simpa only [ZeroAt] using hZero))
      omega
    omega
  refine ⟨length, hPositive, hLength, hNegative, hEnd, ?_⟩
  intro k hZero
  simpa only [length] using
    (Nat.find_min' hExists (show ZeroAt k by
      simpa only [ZeroAt] using hZero))

/-- The interval claim `eq:Nb-zero-interval` in case (N.b).  The final
disjunct encodes the manuscript's least later positive source coordinate by a
finite zero-coordinate interval and records the assumed zero carry before
that endpoint. -/
-- KLSposet.Pinning.nb_zero_interval formalizes \label{eq:Nb-zero-interval} in poset.tex.
theorem nb_zero_interval
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hpOdd : Odd p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (j : ZMod f)
    (hPrev : pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) = 0)
    (hCurrent : pin.pinnedNiveauOneCarry ∅ hEmpty j < 0)
    (hAllNonpositive : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i ≤ 0)
    (huNext : sigma.u (j + 1) = 0)
    (hCases :
      0 < sigma.u j ∨
        (∀ i, sigma.u i = 0) ∨
          (sigma.u j = 0 ∧
            ∃ (endpoint stop : Nat), endpoint < f ∧ stop ≤ endpoint ∧
              (∀ k : Nat, k ≤ endpoint →
                sigma.u (j + (k : ZMod f)) = 0) ∧
              0 < sigma.u (j + ((endpoint + 1 : Nat) : ZMod f)) ∧
              pin.pinnedNiveauOneCarry ∅ hEmpty
                (j + (stop : ZMod f)) = 0)) :
    ∃ length : Nat,
      1 ≤ length ∧ length < f ∧
        (∀ k : Nat, k < length →
          pin.pinnedNiveauOneCarry ∅ hEmpty
            (j + (k : ZMod f)) < 0) ∧
        pin.pinnedNiveauOneCarry ∅ hEmpty
          (j + (length : ZMod f)) = 0 ∧
        ∀ k : Nat, 1 ≤ k → k ≤ length →
          sigma.u (j + (k : ZMod f)) = 0 := by
  rcases nbFirstZeroAfterNegativeBoundary hf
      (pin.pinnedNiveauOneCarry ∅ hEmpty) j hPrev hCurrent
      hAllNonpositive with
    ⟨length, hLengthPositive, hLength, hNegative, hEnd, hLeast⟩
  refine ⟨length, hLengthPositive, hLength, hNegative, hEnd, ?_⟩
  rcases hCases with huCurrent | hCases
  · exact pin.nb_zero_string hp3 hpOdd hsubset hEmpty j hPrev hCurrent
      hAllNonpositive huCurrent huNext hNegative hEnd
  rcases hCases with hAllSourceZero | hLaterPositive
  · intro k _hkPositive _hkUpper
    exact hAllSourceZero _
  · rcases hLaterPositive with
      ⟨_huCurrentZero, endpoint, stop, _hEndpointLength, hStopUpper,
        hSourceZero, _hEndpointPositive, hStopZero⟩
    have hLengthStop : length ≤ stop := hLeast stop hStopZero
    intro k _hkPositive hkUpper
    exact hSourceZero k (le_trans hkUpper (le_trans hLengthStop hStopUpper))

/-- The empty-profile carry at the start of the case-(N.b) interval is
exactly `-1`; consequently the target coordinate is one larger than the
source coordinate and the latter is strictly below `p`. -/
theorem nbBaseStartCoordinates
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (j : ZMod f)
    (hPrev : pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) = 0)
    (hCurrent : pin.pinnedNiveauOneCarry ∅ hEmpty j < 0)
    (huNext : sigma.u (j + 1) = 0) :
    pin.pinnedNiveauOneCarry ∅ hEmpty j = -1 ∧
      sigma'.u j = sigma.u j + 1 ∧ sigma.u j < p := by
  have hNotExceptional : ¬ ExceptionalCarryPair sigma sigma' := by
    intro hExceptional
    rcases hExceptional with ⟨rfl, hu, hu', ht⟩
    exact (exceptionalSemisimpleCharacterSets_incomparable hf chars sigma
      sigma' hu hu' ht).1 hsubset
  have hBaseBound : ∀ i,
      |pin.pinnedNiveauOneCarry ∅ hEmpty i| ≤ 2 :=
    (pin.pinnedNiveauOneCarry_bound_or_exception hp3 ∅ hEmpty).resolve_right
      hNotExceptional
  have hCurrentEq : pin.pinnedNiveauOneCarry ∅ hEmpty j = -1 := by
    let xCurrent := pin.pinnedNiveauOneCarry ∅ hEmpty j
    let xNext := pin.pinnedNiveauOneCarry ∅ hEmpty (j + 1)
    let y := niveauOneCarryInput sigma sigma' ∅
      (pin.niveauOneTarget ∅ hEmpty) (j + 1)
    change xCurrent = -1
    change xCurrent < 0 at hCurrent
    have hEquation : y = (p : Int) * xCurrent - xNext := by
      have hSpec := pin.pinnedNiveauOneCarry_spec ∅ hEmpty (j + 1)
      rw [show j + 1 - 1 = j by ring] at hSpec
      simpa only [y, xCurrent, xNext] using hSpec
    have hInputBound : |y| ≤ (p : Int) := by
      have huTargetUpper : (sigma'.u (j + 1) : Int) ≤ (p : Int) := by
        exact_mod_cast sigma'.u_le (j + 1)
      have huTargetNonnegative : (0 : Int) ≤ sigma'.u (j + 1) := by
        positivity
      dsimp only [y, niveauOneCarryInput]
      rw [huNext]
      simp only [Nat.cast_zero, mul_zero, sub_zero, abs_mul,
        Profile.abs_sign, one_mul, abs_of_nonneg huTargetNonnegative]
      exact huTargetUpper
    rw [hEquation] at hInputBound
    have hCurrentBound : |xCurrent| ≤ 2 := by
      simpa only [xCurrent] using hBaseBound j
    have hNextBound : |xNext| ≤ 2 := by
      simpa only [xNext] using hBaseBound (j + 1)
    rcases abs_le.mp hCurrentBound with ⟨hCurrentLower, hCurrentUpper⟩
    rcases abs_le.mp hNextBound with ⟨hNextLower, hNextUpper⟩
    rw [abs_le] at hInputBound
    rcases hInputBound with ⟨hInputLower, hInputUpper⟩
    interval_cases xCurrent <;> interval_cases xNext <;> omega
  have hCoordinate :=
    (pin.negativeBoundary_emptyCarry_coordinate hEmpty j hPrev hCurrent).2.1
  have hUpper :=
    (pin.negativeBoundary_emptyCarry_coordinate hEmpty j hPrev hCurrent).2.2
  rw [hCurrentEq] at hCoordinate hUpper
  refine ⟨hCurrentEq, ?_, ?_⟩
  · exact_mod_cast (show (sigma'.u j : Int) = (sigma.u j : Int) + 1 by omega)
  · exact_mod_cast (show (sigma.u j : Int) < p by omega)

/-- At the first zero empty-profile carry after the negative interval, a
negative predecessor and a zero source coordinate force predecessor carry
`-1` and target coordinate `p`. -/
theorem niveauOne_nbBaseEndpointTargetCoordinate
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod f) (hu : sigma.u i = 0)
    (hPrevNegative : pin.pinnedNiveauOneCarry ∅ hEmpty (i - 1) < 0)
    (hAt : pin.pinnedNiveauOneCarry ∅ hEmpty i = 0) :
    pin.pinnedNiveauOneCarry ∅ hEmpty (i - 1) = -1 ∧ sigma'.u i = p := by
  have hEquation := pin.pinnedNiveauOneCarry_spec ∅ hEmpty i
  have huUpper : (sigma'.u i : Int) ≤ p := by
    exact_mod_cast sigma'.u_le i
  have huNonnegative : (0 : Int) ≤ sigma'.u i := by positivity
  by_cases hi : i ∈ pin.niveauOneTarget ∅ hEmpty
  · simp [niveauOneCarryInput, Profile.sign, Profile.indicator,
      Profile.Contains, Profile.set, hu, hAt, hi] at hEquation
    constructor <;> nlinarith
  · simp [niveauOneCarryInput, Profile.sign, Profile.indicator,
      Profile.Contains, Profile.set, hu, hAt, hi] at hEquation
    nlinarith

/-- Arithmetic rigidity at the start of the case-(N.b) interval.  Relative
parity with base carries `0,-1`, the sharp bounds, and the carry equation
leave the manuscript's two possibilities: the exceptional negative profile
carry can occur only when the source coordinate is zero, while every other
case has profile carry `1`. -/
theorem nbStartCarryStep {p u target : Nat} (hp3 : 3 ≤ p)
    {epsilon xPrev xAt : Int}
    (huStrict : u < p) (hTarget : target = u + 1)
    (hEpsilon : epsilon = 1 ∨ epsilon = -1)
    (hPrevBound : |xPrev| ≤ 2) (hAtBound : |xAt| ≤ 2)
    (hPrevEven : Even xPrev) (hAtParity : Even (xAt - (-1)))
    (hEquation : epsilon * (target : Int) + (u : Int) =
      (p : Int) * xPrev - xAt) :
    (u = 0 ∧ target = 1 ∧ xPrev = 0 ∧ xAt = -1) ∨ xAt = 1 := by
  rcases abs_le.mp hPrevBound with ⟨hPrevLower, hPrevUpper⟩
  rcases abs_le.mp hAtBound with ⟨hAtLower, hAtUpper⟩
  rcases hPrevEven with ⟨zPrev, hzPrev⟩
  rcases hAtParity with ⟨zAt, hzAt⟩
  rw [hTarget] at hEquation ⊢
  rcases hEpsilon with hEpsilon | hEpsilon <;> rw [hEpsilon] at hEquation
  all_goals interval_cases xPrev <;> interval_cases xAt <;> omega

/-- The niveau-one start-carry alternative in case (N.b), obtained directly
from the actual pinned carries of a compatible profile selecting `j`. -/
theorem niveauOne_nbStartCarryAlternative
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈ compatibleProfiles hp hf chars sigma sigma')
    (j : ZMod f) (hj : j ∈ J)
    (hBasePrev : pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) = 0)
    (hBaseAt : pin.pinnedNiveauOneCarry ∅ hEmpty j = -1)
    (huTarget : sigma'.u j = sigma.u j + 1)
    (huStrict : sigma.u j < p) :
    (sigma.u j = 0 ∧ sigma'.u j = 1 ∧
        pin.pinnedNiveauOneCarry J hJ (j - 1) = 0 ∧
        pin.pinnedNiveauOneCarry J hJ j = -1) ∨
      pin.pinnedNiveauOneCarry J hJ j = 1 := by
  have hBounds := (pin.pinnedNiveauOneCarry_bound_or_exception hp3 J hJ)
    |>.resolve_right hNotExceptional
  have hPrevParity := pin.pairedCarry_difference_even hEmpty (.niveauOne J) hJ
    (j - 1)
  have hAtParity := pin.pairedCarry_difference_even hEmpty (.niveauOne J) hJ j
  simp only [sameNiveauCarry, baseCarryAt, hBasePrev, sub_zero] at hPrevParity
  simp only [sameNiveauCarry, baseCarryAt, hBaseAt] at hAtParity
  have hSourceSign : (Profile.niveauOne J).sign j = -1 :=
    (Profile.sign_eq_neg_one_iff (.niveauOne J) j).2 hj
  let epsilon := (Profile.niveauOne (pin.niveauOneTarget J hJ)).sign j
  have hEpsilon : epsilon = 1 ∨ epsilon = -1 := by
    by_cases hmem : j ∈ pin.niveauOneTarget J hJ
    · right
      simp [epsilon, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hmem]
    · left
      simp [epsilon, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hmem]
  have hEquationRaw := pin.pinnedNiveauOneCarry_spec J hJ j
  have hEquation : epsilon * (sigma'.u j : Int) + (sigma.u j : Int) =
      (p : Int) * pin.pinnedNiveauOneCarry J hJ (j - 1) -
        pin.pinnedNiveauOneCarry J hJ j := by
    simp only [niveauOneCarryInput, hSourceSign] at hEquationRaw
    norm_num at hEquationRaw
    exact hEquationRaw
  exact nbStartCarryStep hp3 huStrict huTarget hEpsilon
    (hBounds (j - 1)) (hBounds j) hPrevParity hAtParity hEquation

/-- The doubled-index start-carry alternative in case (N.b). -/
theorem niveauTwo_nbStartCarryAlternative
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (a : ZMod (2 * f)) (ha : a ∈ J)
    (hBasePrev : pin.pinnedNiveauOneCarry ∅ hEmpty
      (periodicIndex hf (a - 1)) = 0)
    (hBaseAt : pin.pinnedNiveauOneCarry ∅ hEmpty
      (periodicIndex hf a) = -1)
    (huTarget : sigma'.periodicU hf a = sigma.periodicU hf a + 1)
    (huStrict : sigma.periodicU hf a < p) :
    (sigma.periodicU hf a = 0 ∧ sigma'.periodicU hf a = 1 ∧
        pin.pinnedNiveauTwoCarry J hComplementary hJ (a - 1) = 0 ∧
        pin.pinnedNiveauTwoCarry J hComplementary hJ a = -1) ∨
      pin.pinnedNiveauTwoCarry J hComplementary hJ a = 1 := by
  have hBounds := pin.pinnedNiveauTwoCarry_abs_le_two hp3 J hComplementary hJ
  have hPrevParity := pin.pairedCarry_difference_even hEmpty
    (.niveauTwo J hComplementary) hJ (a - 1)
  have hAtParity := pin.pairedCarry_difference_even hEmpty
    (.niveauTwo J hComplementary) hJ a
  simp only [sameNiveauCarry, baseCarryAt, hBasePrev, sub_zero] at hPrevParity
  simp only [sameNiveauCarry, baseCarryAt, hBaseAt] at hAtParity
  have hSourceSign : (Profile.niveauTwo J hComplementary).sign a = -1 :=
    (Profile.sign_eq_neg_one_iff (.niveauTwo J hComplementary) a).2 ha
  let epsilon := (Profile.niveauTwo (pin.niveauTwoTarget J hComplementary hJ)
    (pin.niveauTwoTarget_complementary J hComplementary hJ)).sign a
  have hEpsilon : epsilon = 1 ∨ epsilon = -1 := by
    by_cases hmem : a ∈ pin.niveauTwoTarget J hComplementary hJ
    · right
      simp [epsilon, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hmem]
    · left
      simp [epsilon, Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hmem]
  have hEquationRaw := pin.pinnedNiveauTwoCarry_spec J hComplementary hJ a
  have hEquation : epsilon * (sigma'.periodicU hf a : Int) +
        (sigma.periodicU hf a : Int) =
      (p : Int) * pin.pinnedNiveauTwoCarry J hComplementary hJ (a - 1) -
        pin.pinnedNiveauTwoCarry J hComplementary hJ a := by
    simp only [niveauTwoCarryInput, hSourceSign] at hEquationRaw
    norm_num at hEquationRaw
    exact hEquationRaw
  exact nbStartCarryStep hp3 huStrict huTarget hEpsilon
    (hBounds (a - 1)) (hBounds a) hPrevParity hAtParity hEquation

/-- At the zero endpoint of a negative base-carry interval, every compatible
niveau-one profile has zero current carry. -/
theorem niveauOne_nbEndpointCarryZero
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈ compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod f) (hu : sigma.u i = 0) (hu' : sigma'.u i = p)
    (hBasePrev : pin.pinnedNiveauOneCarry ∅ hEmpty (i - 1) = -1)
    (hBaseAt : pin.pinnedNiveauOneCarry ∅ hEmpty i = 0) :
    pin.pinnedNiveauOneCarry J hJ i = 0 := by
  have hBound := (pin.pinnedNiveauOneCarry_bound_or_exception hp3 J hJ)
    |>.resolve_right hNotExceptional
  have hEpsilon :
      (Profile.niveauOne (pin.niveauOneTarget J hJ)).sign i = 1 ∨
        (Profile.niveauOne (pin.niveauOneTarget J hJ)).sign i = -1 := by
    by_cases hi : i ∈ pin.niveauOneTarget J hJ
    · right
      simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hi]
    · left
      simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hi]
  have hPrevOdd : Odd (pin.pinnedNiveauOneCarry J hJ (i - 1)) := by
    have hParity := pin.pairedCarry_difference_even hEmpty (.niveauOne J) hJ
      (i - 1)
    simp only [sameNiveauCarry, baseCarryAt, hBasePrev] at hParity
    rcases hParity with ⟨z, hz⟩
    exact ⟨z - 1, by omega⟩
  have hAtEven : Even (pin.pinnedNiveauOneCarry J hJ i) := by
    have hParity := pin.pairedCarry_difference_even hEmpty (.niveauOne J) hJ i
    simpa only [sameNiveauCarry, baseCarryAt, hBaseAt, sub_zero] using hParity
  have hEquation := pin.niveauOne_paCarryEquation J hJ i hu
  rw [hu'] at hEquation
  rcases paEndpointCarryStep hp3 hEpsilon (hBound (i - 1)) (hBound i)
      hPrevOdd hAtEven hEquation with hPositive | hNegative
  · exact hPositive.2.1
  · exact hNegative.2.1

/-- The doubled-index endpoint carry calculation for case (N.b). -/
theorem niveauTwo_nbEndpointCarryZero
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ k, k ∈ J ↔ k + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod (2 * f))
    (hu : sigma.periodicU hf i = 0) (hu' : sigma'.periodicU hf i = p)
    (hBasePrev : pin.pinnedNiveauOneCarry ∅ hEmpty
      (periodicIndex hf (i - 1)) = -1)
    (hBaseAt : pin.pinnedNiveauOneCarry ∅ hEmpty
      (periodicIndex hf i) = 0) :
    pin.pinnedNiveauTwoCarry J hComplementary hJ i = 0 := by
  have hBound := pin.pinnedNiveauTwoCarry_abs_le_two hp3 J hComplementary hJ
  have hEpsilon :
      (Profile.niveauTwo (pin.niveauTwoTarget J hComplementary hJ)
        (pin.niveauTwoTarget_complementary J hComplementary hJ)).sign i = 1 ∨
      (Profile.niveauTwo (pin.niveauTwoTarget J hComplementary hJ)
        (pin.niveauTwoTarget_complementary J hComplementary hJ)).sign i = -1 := by
    by_cases hi : i ∈ pin.niveauTwoTarget J hComplementary hJ
    · right
      simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hi]
    · left
      simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hi]
  have hPrevOdd :
      Odd (pin.pinnedNiveauTwoCarry J hComplementary hJ (i - 1)) := by
    have hParity := pin.pairedCarry_difference_even hEmpty
      (.niveauTwo J hComplementary) hJ (i - 1)
    simp only [sameNiveauCarry, baseCarryAt, hBasePrev] at hParity
    rcases hParity with ⟨z, hz⟩
    exact ⟨z - 1, by omega⟩
  have hAtEven : Even (pin.pinnedNiveauTwoCarry J hComplementary hJ i) := by
    have hParity := pin.pairedCarry_difference_even hEmpty
      (.niveauTwo J hComplementary) hJ i
    simpa only [sameNiveauCarry, baseCarryAt, hBaseAt, sub_zero] using hParity
  have hEquation := pin.niveauTwo_paCarryEquation J hComplementary hJ i hu
  rw [hu'] at hEquation
  rcases paEndpointCarryStep hp3 hEpsilon (hBound (i - 1)) (hBound i)
      hPrevOdd hAtEven hEquation with hPositive | hNegative
  · exact hPositive.2.1
  · exact hNegative.2.1

/-- Once the case-(N.b) start alternative and endpoint carry have been
identified, a niveau-one profile selecting both modified coordinates admits
the required target profile.  The exceptional negative start toggles only the
initial coordinate; the positive start toggles the remaining zero interval. -/
theorem niveauOne_nbProfileExponentWitness_of_carries
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈
      compatibleProfiles hp hf chars sigma sigma')
    (j : ZMod f) (valid : sigma.ThetaValid j)
    (hj : j ∈ J) (hj1 : j + 1 ∈ J)
    (hLength : length + 1 < f)
    (hSourceZero : ∀ k, k ≤ length →
      sigma.u (j + (k + 1 : Nat)) = 0)
    (hStart :
      (sigma.u j = 0 ∧ sigma'.u j = 1 ∧
          pin.pinnedNiveauOneCarry J hJ (j - 1) = 0 ∧
          pin.pinnedNiveauOneCarry J hJ j = -1) ∨
        pin.pinnedNiveauOneCarry J hJ j = 1)
    (hEnd : pin.pinnedNiveauOneCarry J hJ
      (j + (length + 1 : Nat)) = 0) :
    ∃ K : Set (ZMod f),
      profileLeftExponent hf (sigma.theta hf j valid) (.niveauOne J) =
        profileLeftExponent hf sigma' (.niveauOne K) := by
  classical
  let K : Set (ZMod f) := pin.niveauOneTarget J hJ
  have hPair : profileCharacterPair hp hf chars sigma (.niveauOne J) =
      profileCharacterPair hp hf chars sigma' (.niveauOne K) := by
    rw [← pin.niveauOneTarget_spec J hJ]
    exact pin.target_pair_eq (.niveauOne J) hJ
  have hCongr := niveauOneProfileSum_congr_left_of_pair_eq hp hf chars
    sigma sigma' J K hPair
  have hTheta := profileLeftExponent_theta_niveauOne_of_mem_mem
    (by omega : 1 ≤ p) hf sigma j valid J hj hj1
  rcases hStart with hNegative | hPositive
  · have hEquation := pin.niveauOne_paCarryEquation J hJ j hNegative.1
    have hjTarget : j ∉ K := by
      intro hjK
      have hSign : (Profile.niveauOne K).sign j = -1 := by
        simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set,
          hjK]
      rw [hSign, hNegative.2.1, hNegative.2.2.1, hNegative.2.2.2] at hEquation
      norm_num at hEquation
    have hToggle := niveauOne_pbSingletonToggle hf sigma' K j hjTarget
      hNegative.2.1
    refine ⟨symmDiff K {j}, ?_⟩
    rw [hTheta]
    simp only [profileLeftExponent, CharacterExponent.niveauOne.injEq]
    rw [hToggle]
    linear_combination hCongr
  · let T : Set (ZMod f) := ↑(paCyclicInterval j length)
    have hSigned := pin.niveauOne_pbSignedIntervalWeightedSum J hJ j hLength
      hSourceZero hPositive hEnd
    have hToggle := niveauOneProfileSum_symmDiff_eq_add_signed hf sigma' K T
    have hfun :
        (fun i : ZMod f ↦
          ((Profile.niveauOne T).indicator i : Int) *
            (Profile.niveauOne K).sign i * (sigma'.u i : Int)) =
          (fun i : ZMod f ↦ T.indicator (fun _ ↦ (1 : Int)) i *
            ((Profile.niveauOne K).sign i * (sigma'.u i : Int))) := by
      funext i
      by_cases hi : i ∈ T <;>
        simp [Profile.indicator, Profile.Contains, Profile.set, Set.indicator,
          hi]
    rw [hfun, hSigned] at hToggle
    refine ⟨symmDiff K T, ?_⟩
    rw [hTheta]
    simp only [profileLeftExponent, CharacterExponent.niveauOne.injEq]
    rw [hToggle]
    linear_combination hCongr

/-- The doubled-index profile-exponent witness for the two case-(N.b) start
alternatives. -/
theorem niveauTwo_nbProfileExponentWitness_of_carries
    {p f length : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (a : ZMod (2 * f))
    (valid : sigma.ThetaValid (periodicIndex hf a))
    (ha : a ∈ J) (ha1 : a + 1 ∈ J)
    (hLength : length + 1 < f)
    (hSourceZero : ∀ k, k ≤ length →
      sigma.periodicU hf (a + (k + 1 : Nat)) = 0)
    (hStart :
      (sigma.periodicU hf a = 0 ∧ sigma'.periodicU hf a = 1 ∧
          pin.pinnedNiveauTwoCarry J hComplementary hJ (a - 1) = 0 ∧
          pin.pinnedNiveauTwoCarry J hComplementary hJ a = -1) ∨
        pin.pinnedNiveauTwoCarry J hComplementary hJ a = 1)
    (hEnd : pin.pinnedNiveauTwoCarry J hComplementary hJ
      (a + (length + 1 : Nat)) = 0) :
    ∃ (K : Set (ZMod (2 * f))) (hK : ∀ i, i ∈ K ↔ i + f ∉ K),
      profileLeftExponent hf
          (sigma.theta hf (periodicIndex hf a) valid)
          (.niveauTwo J hComplementary) =
        profileLeftExponent hf sigma' (.niveauTwo K hK) := by
  classical
  let K : Set (ZMod (2 * f)) := pin.niveauTwoTarget J hComplementary hJ
  let hK : ∀ i, i ∈ K ↔ i + f ∉ K :=
    pin.niveauTwoTarget_complementary J hComplementary hJ
  have hPair :
      profileCharacterPair hp hf chars sigma (.niveauTwo J hComplementary) =
        profileCharacterPair hp hf chars sigma' (.niveauTwo K hK) := by
    rw [← pin.niveauTwoTarget_spec J hComplementary hJ]
    exact pin.target_pair_eq (.niveauTwo J hComplementary) hJ
  have hCongr := niveauTwoProfileSum_congr_left_of_pair_eq hp hf chars
    sigma sigma' J K hComplementary hK hPair
  have hTheta := profileLeftExponent_theta_niveauTwo_of_mem_mem hp hf sigma a
    valid J hComplementary ha ha1
  rcases hStart with hNegative | hPositive
  · have hEquation := pin.niveauTwo_paCarryEquation J hComplementary hJ a
      hNegative.1
    have haTarget : a ∉ K := by
      intro haK
      have hSign : (Profile.niveauTwo K hK).sign a = -1 := by
        simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set,
          haK]
      rw [hSign, hNegative.2.1, hNegative.2.2.1, hNegative.2.2.2] at hEquation
      norm_num at hEquation
    let T : Set (ZMod (2 * f)) :=
      periodicIndexSet hf {periodicIndex hf a}
    let L : Set (ZMod (2 * f)) := symmDiff K T
    have hL : ∀ i, i ∈ L ↔ i + f ∉ L := by
      intro i
      simp only [L, T, Set.mem_symmDiff, periodicIndexSet, Set.mem_setOf_eq,
        Set.mem_singleton_iff, periodicIndex_add_half]
      have hKi := hK i
      tauto
    have hToggle := niveauTwo_pbPeriodicSingletonToggle hf sigma' K hK a
      haTarget hNegative.2.1
    change niveauTwoProfileSum hf sigma' L = _ at hToggle
    refine ⟨L, hL, ?_⟩
    rw [hTheta]
    simp only [profileLeftExponent, CharacterExponent.niveauTwo.injEq]
    rw [hToggle]
    linear_combination hCongr
  · let T : Set (ZMod (2 * f)) := periodicIndexSet hf
        (↑(paCyclicInterval (periodicIndex hf a) length) : Set (ZMod f))
    let L : Set (ZMod (2 * f)) := symmDiff K T
    have hL : ∀ i, i ∈ L ↔ i + f ∉ L := by
      intro i
      simp only [L, T, Set.mem_symmDiff, periodicIndexSet, Set.mem_setOf_eq,
        periodicIndex_add_half]
      have hKi := hK i
      tauto
    have hSigned := pin.niveauTwo_pbSignedPeriodicIntervalWeightedSum J
      hComplementary hJ a hLength hSourceZero hPositive hEnd
    have hToggle := niveauTwoProfileSum_symmDiff_eq_add_signed hf sigma' K T hK
    rw [hSigned] at hToggle
    change niveauTwoProfileSum hf sigma' L = _ at hToggle
    refine ⟨L, hL, ?_⟩
    rw [hTheta]
    simp only [profileLeftExponent, CharacterExponent.niveauTwo.injEq]
    rw [hToggle]
    linear_combination hCongr

/-- Proposition `prop:Nb`: a nonpositive empty carry with a zero-to-negative
boundary and the manuscript's stated zero-coordinate alternative gives the
`theta_j` support containment. -/
-- KLSposet.Pinning.nb_theta_support_subset formalizes \label{prop:Nb} in poset.tex.
theorem nb_theta_support_subset
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hpOdd : Odd p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (j : ZMod f)
    (hPrev : pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) = 0)
    (hCurrent : pin.pinnedNiveauOneCarry ∅ hEmpty j < 0)
    (hAllNonpositive : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i ≤ 0)
    (huNext : sigma.u (j + 1) = 0)
    (hCases :
      0 < sigma.u j ∨
        (∀ i, sigma.u i = 0) ∨
          (sigma.u j = 0 ∧
            ∃ (endpoint stop : Nat), endpoint < f ∧ stop ≤ endpoint ∧
              (∀ k : Nat, k ≤ endpoint →
                sigma.u (j + (k : ZMod f)) = 0) ∧
              0 < sigma.u (j + ((endpoint + 1 : Nat) : ZMod f)) ∧
              pin.pinnedNiveauOneCarry ∅ hEmpty
                (j + (stop : ZMod f)) = 0)) :
    semisimpleCharacterSet hp hf chars
        (sigma.theta hf j ⟨
          (pin.nbBaseStartCoordinates hp3 hsubset hEmpty j hPrev hCurrent
            huNext).2.2,
          huNext⟩) ⊆
      semisimpleCharacterSet hp hf chars sigma' := by
  classical
  have hBaseStart := pin.nbBaseStartCoordinates hp3 hsubset hEmpty j hPrev
    hCurrent huNext
  have hBaseAt : pin.pinnedNiveauOneCarry ∅ hEmpty j = -1 := hBaseStart.1
  have huTargetStart : sigma'.u j = sigma.u j + 1 := hBaseStart.2.1
  have huStrict : sigma.u j < p := hBaseStart.2.2
  let valid : sigma.ThetaValid j := ⟨huStrict, huNext⟩
  change semisimpleCharacterSet hp hf chars (sigma.theta hf j valid) ⊆
    semisimpleCharacterSet hp hf chars sigma'
  obtain ⟨length, hLengthPositive, hLength, hBaseNegative, hBaseEnd,
      hSourceZero⟩ := pin.nb_zero_interval hp3 hpOdd hsubset hEmpty j hPrev
        hCurrent hAllNonpositive huNext hCases
  let tailLength := length - 1
  have hTailSucc : tailLength + 1 = length := by
    dsimp only [tailLength]
    omega
  have hTailLength : tailLength + 1 < f := by omega
  have hSourceZeroTail : ∀ k, k ≤ tailLength →
      sigma.u (j + (k + 1 : Nat)) = 0 := by
    intro k hk
    exact hSourceZero (k + 1) (by omega) (by omega)
  have hEndIndex : j + (tailLength + 1 : Nat) =
      j + (length : Nat) := by rw [hTailSucc]
  have hBaseEndTail : pin.pinnedNiveauOneCarry ∅ hEmpty
      (j + (tailLength + 1 : Nat)) = 0 := by
    rw [hEndIndex]
    exact hBaseEnd
  have hEndPredIndex : j + (length : ZMod f) - 1 =
      j + ((length - 1 : Nat) : ZMod f) := by
    have hLengthSplit : length = length - 1 + 1 := by omega
    conv_lhs => rw [hLengthSplit]
    push_cast
    ring
  have hBaseEndPrevNegative : pin.pinnedNiveauOneCarry ∅ hEmpty
      (j + (length : ZMod f) - 1) < 0 := by
    rw [hEndPredIndex]
    exact hBaseNegative (length - 1) (by omega)
  have huEnd : sigma.u (j + (length : ZMod f)) = 0 :=
    hSourceZero length hLengthPositive le_rfl
  have hBaseEndpoint := pin.niveauOne_nbBaseEndpointTargetCoordinate hEmpty
    (j + (length : ZMod f)) huEnd hBaseEndPrevNegative hBaseEnd
  have hBaseEndPrev : pin.pinnedNiveauOneCarry ∅ hEmpty
      (j + (length : ZMod f) - 1) = -1 := hBaseEndpoint.1
  have huTargetEnd : sigma'.u (j + (length : ZMod f)) = p :=
    hBaseEndpoint.2
  have hNotExceptional : ¬ ExceptionalCarryPair sigma sigma' := by
    intro hExceptional
    rcases hExceptional with ⟨rfl, hu, hu', ht⟩
    exact (exceptionalSemisimpleCharacterSets_incomparable hf chars sigma
      sigma' hu hu' ht).1 hsubset
  have hNoncritical : sigma' ≠ PhantomWeight.critical p f sigma'.t :=
    pin.zero_source_and_zero_emptyCarry_target_not_critical hp3 hsubset hEmpty
      (j + 1) (j - 1) huNext hPrev sigma'.t
  apply pb_theta_support_subset_of_profileExponentWitnesses hp3 hsubset
    hNoncritical j valid
  · intro J hJ hj hj1
    have hStart := pin.niveauOne_nbStartCarryAlternative hp3 hNotExceptional
      hEmpty J hJ j hj hPrev hBaseAt huTargetStart huStrict
    have hEnd := pin.niveauOne_nbEndpointCarryZero hp3 hNotExceptional hEmpty
      J hJ (j + (length : ZMod f)) huEnd huTargetEnd hBaseEndPrev hBaseEnd
    exact pin.niveauOne_nbProfileExponentWitness_of_carries J hJ j valid hj hj1
      hTailLength hSourceZeroTail hStart (by simpa only [hEndIndex] using hEnd)
  · intro J hComplementary hJ a haIndex ha ha1
    have hPeriodic (k : Nat) :
        periodicIndex hf (a + (k : ZMod (2 * f))) =
          j + (k : ZMod f) := by
      rw [periodicIndex_eq_castHom, map_add, map_natCast,
        ← periodicIndex_eq_castHom hf a, haIndex]
    have hBasePrevA : pin.pinnedNiveauOneCarry ∅ hEmpty
        (periodicIndex hf (a - 1)) = 0 := by
      rw [periodicIndex_sub_one, haIndex]
      exact hPrev
    have hBaseAtA : pin.pinnedNiveauOneCarry ∅ hEmpty
        (periodicIndex hf a) = -1 := by rw [haIndex]; exact hBaseAt
    have huTargetStartA : sigma'.periodicU hf a =
        sigma.periodicU hf a + 1 := by
      simpa only [PhantomWeight.periodicU, haIndex] using huTargetStart
    have huStrictA : sigma.periodicU hf a < p := by
      simpa only [PhantomWeight.periodicU, haIndex] using huStrict
    have hSourceZeroA : ∀ k, k ≤ tailLength →
        sigma.periodicU hf (a + (k + 1 : Nat)) = 0 := by
      intro k hk
      simp only [PhantomWeight.periodicU, hPeriodic]
      exact hSourceZeroTail k hk
    have hStart := pin.niveauTwo_nbStartCarryAlternative hp3 hEmpty J
      hComplementary hJ a ha hBasePrevA hBaseAtA huTargetStartA huStrictA
    have hBaseEndPrevIndex : periodicIndex hf
        (a + (length : ZMod (2 * f)) - 1) =
          j + (length : ZMod f) - 1 := by
      rw [periodicIndex_sub_one, hPeriodic]
    have hBaseEndPrevA : pin.pinnedNiveauOneCarry ∅ hEmpty
        (periodicIndex hf (a + (length : ZMod (2 * f)) - 1)) = -1 := by
      rw [hBaseEndPrevIndex]
      exact hBaseEndPrev
    have hBaseEndA : pin.pinnedNiveauOneCarry ∅ hEmpty
        (periodicIndex hf (a + (length : ZMod (2 * f)))) = 0 := by
      rw [hPeriodic]
      exact hBaseEnd
    have huEndA : sigma.periodicU hf
        (a + (length : ZMod (2 * f))) = 0 := by
      simpa only [PhantomWeight.periodicU, hPeriodic] using huEnd
    have huTargetEndA : sigma'.periodicU hf
        (a + (length : ZMod (2 * f))) = p := by
      simpa only [PhantomWeight.periodicU, hPeriodic] using huTargetEnd
    have hEnd := pin.niveauTwo_nbEndpointCarryZero hp3 hEmpty J
      hComplementary hJ (a + (length : ZMod (2 * f))) huEndA huTargetEndA
      hBaseEndPrevA hBaseEndA
    have hWitness := pin.niveauTwo_nbProfileExponentWitness_of_carries J
      hComplementary hJ a (by simpa only [haIndex] using valid) ha ha1
      hTailLength hSourceZeroA hStart (by
        simpa only [hTailSucc] using hEnd)
    simpa only [haIndex] using hWitness

/-- Failure of the case-(N.a) condition gives exactly the three source-
coordinate alternatives used in `prop:Nb`.  In the nonzero case, the first
positive coordinate on the cyclic interval has a zero carry at or before its
predecessor, since otherwise that interval would be a negative string reaching
a positive coordinate. -/
theorem nbCases_of_noNegativeString
    {f : Nat} (hf : 2 ≤ f) (x : ZMod f → Int) (u : ZMod f → Nat)
    (j : ZMod f) (hAllNonpositive : ∀ i, x i ≤ 0)
    (hNoString : ¬ NegativeStringToPositive x u j) :
    0 < u j ∨
      (∀ i, u i = 0) ∨
        (u j = 0 ∧
          ∃ (endpoint stop : Nat), endpoint < f ∧ stop ≤ endpoint ∧
            (∀ k : Nat, k ≤ endpoint →
              u (j + (k : ZMod f)) = 0) ∧
            0 < u (j + ((endpoint + 1 : Nat) : ZMod f)) ∧
            x (j + (stop : ZMod f)) = 0) := by
  classical
  letI : NeZero f := ⟨by omega⟩
  by_cases huCurrentPositive : 0 < u j
  · exact Or.inl huCurrentPositive
  by_cases hAllZero : ∀ i, u i = 0
  · exact Or.inr (Or.inl hAllZero)
  right
  right
  have huCurrentZero : u j = 0 := by omega
  have hSomePositive : ∃ i, 0 < u i := by
    push_neg at hAllZero
    rcases hAllZero with ⟨i, hi⟩
    exact ⟨i, Nat.pos_of_ne_zero hi⟩
  have hExistsBounded : ∃ k : Nat, k < f ∧
      0 < u (j + (k : ZMod f)) := by
    rcases hSomePositive with ⟨i, hi⟩
    let k : Nat := (i - j).val
    have hk : k < f := by
      simpa only [k] using ZMod.val_lt (i - j)
    have hkCast : (k : ZMod f) = i - j := by
      simpa only [k] using ZMod.natCast_zmod_val (i - j)
    refine ⟨k, hk, ?_⟩
    rw [hkCast]
    have hIndex : j + (i - j) = i := by abel
    rw [hIndex]
    exact hi
  let PositiveAt : Nat → Prop := fun k => 0 < u (j + (k : ZMod f))
  have hExists : ∃ k : Nat, PositiveAt k := by
    rcases hExistsBounded with ⟨k, _hk, hPositive⟩
    exact ⟨k, hPositive⟩
  let first := Nat.find hExists
  have hFirstPositive : PositiveAt first := by
    simpa only [first] using Nat.find_spec hExists
  have hFirstNonzero : 1 ≤ first := by
    by_contra hnot
    have hFirstZero : first = 0 := by omega
    rw [hFirstZero] at hFirstPositive
    simp only [PositiveAt, Nat.cast_zero, add_zero, huCurrentZero,
      lt_self_iff_false] at hFirstPositive
  have hFirstLt : first < f := by
    rcases hExistsBounded with ⟨k, hk, hPositive⟩
    have hFirstLe : first ≤ k := by
      simpa only [first] using Nat.find_min' hExists hPositive
    omega
  let endpoint := first - 1
  have hEndpointSucc : endpoint + 1 = first := by
    dsimp only [endpoint]
    omega
  have hEndpointLt : endpoint < f := by omega
  have hSourceZero : ∀ k : Nat, k ≤ endpoint →
      u (j + (k : ZMod f)) = 0 := by
    intro k hk
    by_contra hNonzero
    have hPositive : PositiveAt k := by
      exact Nat.pos_of_ne_zero hNonzero
    have hFirstLe : first ≤ k := by
      simpa only [first] using Nat.find_min' hExists hPositive
    omega
  have hStop : ∃ stop : Nat, stop ≤ endpoint ∧
      x (j + (stop : ZMod f)) = 0 := by
    by_contra hNoStop
    push_neg at hNoStop
    apply hNoString
    refine ⟨endpoint, ?_, ?_⟩
    · intro k hk
      refine ⟨?_, hSourceZero k hk⟩
      have hNonpositive := hAllNonpositive (j + (k : ZMod f))
      have hNonzero := hNoStop k hk
      omega
    · have hPositive : 0 < u
          (j + ((endpoint + 1 : Nat) : ZMod f)) := by
        rw [hEndpointSucc]
        exact hFirstPositive
      simpa only [Nat.cast_add, Nat.cast_one] using hPositive
  rcases hStop with ⟨stop, hStopUpper, hStopZero⟩
  refine ⟨huCurrentZero, endpoint, stop, hEndpointLt, hStopUpper,
    hSourceZero, ?_, hStopZero⟩
  have hPositive : 0 < u
      (j + ((endpoint + 1 : Nat) : ZMod f)) := by
    rw [hEndpointSucc]
    exact hFirstPositive
  exact hPositive

/-- In minimal case (N.b), the preliminary reduction supplies the zero
successor coordinate and hence validity of `theta_j`. -/
theorem nbMinimalThetaValid
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hMinimal : pin.IsMinimal hEmpty) (hNe : sigma ≠ sigma')
    (hAllNonpositive : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i ≤ 0)
    (j : ZMod f)
    (hPrev : pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) = 0)
    (hCurrent : pin.pinnedNiveauOneCarry ∅ hEmpty j < 0)
    (hNoString : ¬ NegativeStringToPositive
      (pin.pinnedNiveauOneCarry ∅ hEmpty) sigma.u j) :
    sigma.ThetaValid j := by
  have huNext := (pin.preliminaries hp3 hsubset hEmpty hMinimal hNe).2.2.1
    j hAllNonpositive hPrev hCurrent hNoString
  exact (pin.negativeBoundary_theta_validNoninvertible hEmpty j hPrev
    hCurrent huNext).1

/-- The final sentence of `prop:Nb`: the named case-(N.b) boundary under a
minimal pinning satisfies the proposition's source-coordinate alternatives,
so the direct case-(N.b) theta containment applies. -/
-- KLSposet.Pinning.nb_theta_support_subset_of_minimalNegativeBoundaryNoPositive formalizes \label{prop:Nb} in poset.tex.
theorem nb_theta_support_subset_of_minimalNegativeBoundaryNoPositive
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hpOdd : Odd p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hMinimal : pin.IsMinimal hEmpty) (hNe : sigma ≠ sigma')
    (_hCase : CarrySixCase (pin.pinnedNiveauOneCarry ∅ hEmpty) sigma.u)
    (hAllNonpositive : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i ≤ 0)
    (j : ZMod f)
    (hPrev : pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) = 0)
    (hCurrent : pin.pinnedNiveauOneCarry ∅ hEmpty j < 0)
    (hNoString : ¬ NegativeStringToPositive
      (pin.pinnedNiveauOneCarry ∅ hEmpty) sigma.u j) :
    semisimpleCharacterSet hp hf chars
        (sigma.theta hf j (pin.nbMinimalThetaValid hp3 hsubset hEmpty
          hMinimal hNe hAllNonpositive j hPrev hCurrent hNoString)) ⊆
      semisimpleCharacterSet hp hf chars sigma' := by
  let valid := pin.nbMinimalThetaValid hp3 hsubset hEmpty hMinimal hNe
    hAllNonpositive j hPrev hCurrent hNoString
  have huNext : sigma.u (j + 1) = 0 := valid.2
  have hCases := nbCases_of_noNegativeString hf
    (pin.pinnedNiveauOneCarry ∅ hEmpty) sigma.u j hAllNonpositive hNoString
  change semisimpleCharacterSet hp hf chars (sigma.theta hf j valid) ⊆
    semisimpleCharacterSet hp hf chars sigma'
  exact pin.nb_theta_support_subset hp3 hpOdd hsubset hEmpty j hPrev hCurrent
    hAllNonpositive huNext hCases

end Pinning

end KLSposet
