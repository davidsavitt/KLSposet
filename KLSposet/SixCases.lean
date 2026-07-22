import KLSposet.Pinning

set_option autoImplicit false

namespace KLSposet

/-- The four sign patterns used before the manuscript refines the two boundary
cases. -/
inductive CarrySignCase where
  | positive
  | positiveBoundary
  | negativeBoundary
  | negative
deriving DecidableEq

/-- The predicate on a cyclic integer sequence represented by one of the four
sign patterns. -/
def CarrySignCase.Holds {n : Nat} (c : CarrySignCase) (x : ZMod n → Int) : Prop :=
  match c with
  | .positive => ∀ i, 0 < x i
  | .positiveBoundary => ∃ j, x (j - 1) ≤ 0 ∧ 0 < x j
  | .negativeBoundary =>
      (∀ i, x i ≤ 0) ∧ ∃ j, x (j - 1) = 0 ∧ x j < 0
  | .negative => ∀ i, x i < 0

/-- A nonconstant truth value on a finite cycle has a false-to-true boundary. -/
theorem exists_cyclic_predicate_boundary {n : Nat} (hn : 1 ≤ n)
    (P : ZMod n → Prop) [DecidablePred P]
    (hExists : ∃ i, P i) (hNotAll : ¬ ∀ i, P i) :
    ∃ j, ¬ P (j - 1) ∧ P j := by
  letI : NeZero n := ⟨by omega⟩
  by_contra hBoundary
  have hstep (j : ZMod n) (hj : P j) : P (j - 1) := by
    by_contra hprev
    exact hBoundary ⟨j, hprev, hj⟩
  rcases hExists with ⟨i, hi⟩
  apply hNotAll
  intro j
  have hiter : ∀ m : Nat, P (i - (m : ZMod n)) := by
    intro m
    induction m with
    | zero => simpa using hi
    | succ m ih =>
        have := hstep (i - (m : ZMod n)) ih
        convert this using 1
        push_cast
        ring
  have hcast : ((((i - j).val : Nat) : ZMod n)) = i - j :=
    ZMod.natCast_zmod_val (i - j)
  have hj := hiter (i - j).val
  rw [hcast] at hj
  convert hj using 1
  ring

/-- The four sign patterns are exhaustive and mutually exclusive for a
nonzero cyclic integer sequence. This is the four-case division preceding the
six cases at poset.tex lines 1068--1074. -/
theorem existsUnique_carrySignCase {n : Nat} (hn : 1 ≤ n)
    (x : ZMod n → Int) (hNotZero : ¬ ∀ i, x i = 0) :
    ∃! c : CarrySignCase, CarrySignCase.Holds c x := by
  classical
  by_cases hSomePositive : ∃ i, 0 < x i
  · by_cases hAllPositive : ∀ i, 0 < x i
    · refine ⟨CarrySignCase.positive, hAllPositive, ?_⟩
      intro c hc
      cases c with
      | positive => rfl
      | positiveBoundary =>
          rcases hc with ⟨j, hprev, _⟩
          have := hAllPositive (j - 1)
          omega
      | negativeBoundary =>
          have := hc.1
          rcases hSomePositive with ⟨i, hi⟩
          have := this i
          omega
      | negative =>
          rcases hSomePositive with ⟨i, hi⟩
          have := hc i
          omega
    · have hBoundary := exists_cyclic_predicate_boundary hn
          (fun i => 0 < x i) hSomePositive hAllPositive
      rcases hBoundary with ⟨j, hprev, hj⟩
      have hprev' : x (j - 1) ≤ 0 := by omega
      refine ⟨CarrySignCase.positiveBoundary, ⟨j, hprev', hj⟩, ?_⟩
      intro c hc
      cases c with
      | positive =>
          have := hc (j - 1)
          omega
      | positiveBoundary => rfl
      | negativeBoundary =>
          have := hc.1 j
          omega
      | negative =>
          have := hc j
          omega
  · have hNonpositive : ∀ i, x i ≤ 0 := by
      intro i
      by_contra hi
      exact hSomePositive ⟨i, by omega⟩
    by_cases hAllNegative : ∀ i, x i < 0
    · refine ⟨CarrySignCase.negative, hAllNegative, ?_⟩
      intro c hc
      cases c with
      | positive =>
          have := hc 0
          have := hAllNegative 0
          omega
      | positiveBoundary =>
          rcases hc with ⟨j, _, hj⟩
          have := hAllNegative j
          omega
      | negativeBoundary =>
          rcases hc.2 with ⟨j, hprev, _⟩
          have := hAllNegative (j - 1)
          omega
      | negative => rfl
    · have hSomeZero : ∃ i, x i = 0 := by
        push_neg at hAllNegative
        rcases hAllNegative with ⟨i, hi⟩
        exact ⟨i, by have := hNonpositive i; omega⟩
      have hSomeNegative : ∃ i, x i < 0 := by
        push_neg at hNotZero
        rcases hNotZero with ⟨i, hi⟩
        exact ⟨i, by have := hNonpositive i; omega⟩
      have hNotAllNegative : ¬ ∀ i, x i < 0 := by
        intro h
        rcases hSomeZero with ⟨i, hi⟩
        have := h i
        omega
      have hBoundary := exists_cyclic_predicate_boundary hn
        (fun i => x i < 0) hSomeNegative hNotAllNegative
      rcases hBoundary with ⟨j, hprev, hj⟩
      have hprev' : x (j - 1) = 0 := by
        have := hNonpositive (j - 1)
        omega
      refine ⟨CarrySignCase.negativeBoundary, ⟨hNonpositive, j, hprev', hj⟩, ?_⟩
      intro c hc
      cases c with
      | positive =>
          have := hc j
          omega
      | positiveBoundary =>
          rcases hc with ⟨i, _, hi⟩
          have := hNonpositive i
          omega
      | negativeBoundary => rfl
      | negative =>
          have := hc (j - 1)
          omega

/-- The negative string beginning at `j` reaches a positive source coordinate:
all intervening carry and source coordinates have the signs prescribed in
case (N.a). The natural number `length` represents `j' - j`. -/
def NegativeStringToPositive {n : Nat} (x : ZMod n → Int)
    (u : ZMod n → Nat) (j : ZMod n) : Prop :=
  ∃ length : Nat,
    (∀ k : Nat, k ≤ length → x (j + k) < 0 ∧ u (j + k) = 0) ∧
      0 < u (j + (length + 1))

/-- The six mutually named alternatives used by the remainder of the
manuscript. The two negative-boundary constructors split on whether the
chosen zero-to-negative boundary begins a string reaching a positive source
coordinate. -/
inductive CarrySixCase {n : Nat} (x : ZMod n → Int)
    (u : ZMod n → Nat) : Prop where
  | positive (h : ∀ i, 0 < x i)
  | positiveBoundaryPositive (j : ZMod n) (hprev : x (j - 1) ≤ 0)
      (hcurrent : 0 < x j) (hu : 0 < u j)
  | positiveBoundaryZero (j : ZMod n) (hprev : x (j - 1) ≤ 0)
      (hcurrent : 0 < x j) (hu : u j = 0)
  | negativeBoundaryReachesPositive (hall : ∀ i, x i ≤ 0) (j : ZMod n)
      (hprev : x (j - 1) = 0) (hcurrent : x j < 0)
      (hstring : NegativeStringToPositive x u j)
  | negativeBoundaryNoPositive (hall : ∀ i, x i ≤ 0) (j : ZMod n)
      (hprev : x (j - 1) = 0) (hcurrent : x j < 0)
      (hstring : ¬ NegativeStringToPositive x u j)
  | negative (h : ∀ i, x i < 0)

/-- Refining the positive and negative boundary cases gives exactly the six
alternatives listed at poset.tex lines 1075--1081. -/
theorem carrySixCase_of_not_all_zero {n : Nat} (hn : 1 ≤ n)
    (x : ZMod n → Int) (u : ZMod n → Nat)
    (hNotZero : ¬ ∀ i, x i = 0) : CarrySixCase x u := by
  classical
  rcases (existsUnique_carrySignCase hn x hNotZero).exists with ⟨c, hc⟩
  cases c with
  | positive => exact .positive hc
  | positiveBoundary =>
      rcases hc with ⟨j, hprev, hcurrent⟩
      by_cases hu : u j = 0
      · exact .positiveBoundaryZero j hprev hcurrent hu
      · exact .positiveBoundaryPositive j hprev hcurrent (Nat.pos_of_ne_zero hu)
  | negativeBoundary =>
      rcases hc with ⟨hall, j, hprev, hcurrent⟩
      by_cases hstring : NegativeStringToPositive x u j
      · exact .negativeBoundaryReachesPositive hall j hprev hcurrent hstring
      · exact .negativeBoundaryNoPositive hall j hprev hcurrent hstring
  | negative => exact .negative hc

namespace Pinning

/-- For distinct phantom weights, the empty-profile pinned carry is not
identically zero, by the manuscript's all-zero-carry remark. -/
theorem pinnedEmptyCarry_not_all_zero {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hne : sigma ≠ sigma') :
    ¬ ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i = 0 := by
  intro hzero
  apply hne
  have hcarry := pin.pinnedNiveauOneCarry_spec ∅ hEmpty
  have hfun : pin.pinnedNiveauOneCarry ∅ hEmpty = (fun _ => 0) :=
    funext hzero
  rw [hfun] at hcarry
  have hpair :
      profileCharacterPair hp hf chars sigma (.niveauOne ∅) =
        profileCharacterPair hp hf chars sigma'
          (.niveauOne (pin.niveauOneTarget ∅ hEmpty)) := by
    rw [← pin.niveauOneTarget_spec ∅ hEmpty]
    exact pin.target_pair_eq (.niveauOne (∅ : Set (ZMod f))) hEmpty
  exact phantomWeight_eq_of_niveauOne_zero_carry_of_pair_eq hp hf chars
    sigma sigma' ∅ (pin.niveauOneTarget ∅ hEmpty) hpair hcarry

/-- The empty-profile carry of a proper pinned containment lies in one of the
six cases at poset.tex lines 1075--1081. -/
theorem pinnedEmptyCarry_sixCases {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hne : sigma ≠ sigma') :
    CarrySixCase (pin.pinnedNiveauOneCarry ∅ hEmpty) sigma.u :=
  carrySixCase_of_not_all_zero (by omega) _ _
    (pin.pinnedEmptyCarry_not_all_zero hEmpty hne)

/-- The manuscript's objective function for a pinning: the sum of the
absolute values of the empty-profile carry over one full period. -/
noncomputable def emptyCarryCost {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma') : Nat :=
  letI : NeZero f := ⟨by omega⟩
  ∑ i : ZMod f, Int.natAbs (pin.pinnedNiveauOneCarry ∅ hEmpty i)

/-- A pinning is minimal when its empty-profile carry cost is no larger than
the cost of any pinning obtained after replacing the source by an equivalent
phantom weight. -/
def IsMinimal {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma') : Prop :=
  ∀ (tau : PhantomWeight p f),
    PhantomWeight.Equivalent (by omega) hf tau sigma →
      ∀ (other : Pinning hp hf chars tau sigma')
        (hOtherEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
          compatibleProfiles hp hf chars tau sigma'),
        pin.emptyCarryCost hEmpty ≤ other.emptyCarryCost hOtherEmpty

/-- Starting from any pair for which the empty profile is compatible, a
minimal pinning exists after replacing the source by an equivalent phantom
weight. This is the existence convention at poset.tex lines 1086--1090. -/
theorem exists_isMinimal_after_equivalent {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma') :
    ∃ (tau : PhantomWeight p f),
      PhantomWeight.Equivalent (by omega) hf tau sigma ∧
        ∃ (minimalPin : Pinning hp hf chars tau sigma')
          (hMinimalEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
            compatibleProfiles hp hf chars tau sigma'),
          minimalPin.IsMinimal hMinimalEmpty := by
  classical
  let P : Nat → Prop := fun cost =>
    ∃ (tau : PhantomWeight p f),
      PhantomWeight.Equivalent (by omega) hf tau sigma ∧
        ∃ (candidate : Pinning hp hf chars tau sigma')
          (hCandidateEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
            compatibleProfiles hp hf chars tau sigma'),
          candidate.emptyCarryCost hCandidateEmpty = cost
  have hExists : ∃ cost, P cost := by
    refine ⟨pin.emptyCarryCost hEmpty, sigma, ?_, pin, hEmpty, rfl⟩
    exact (PhantomWeight.equivalent_isEquivalence (by omega) hf).refl sigma
  rcases Nat.find_spec hExists with
    ⟨tau, hTau, minimalPin, hMinimalEmpty, hCost⟩
  refine ⟨tau, hTau, minimalPin, hMinimalEmpty, ?_⟩
  intro rho hRho other hOtherEmpty
  have hRhoSigma : PhantomWeight.Equivalent (by omega) hf rho sigma :=
    (PhantomWeight.equivalent_isEquivalence (by omega) hf).trans hRho hTau
  have hOther : P (other.emptyCarryCost hOtherEmpty) :=
    ⟨rho, hRhoSigma, other, hOtherEmpty, rfl⟩
  rw [hCost]
  exact Nat.find_min' hExists hOther

/-- A pinning which uses a prescribed compatible target at one source
profile and arbitrary compatible targets elsewhere. -/
noncomputable def fixedProfilePinning {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (J₀ K₀ : Profile f)
    (hNiveau : J₀.niveau = K₀.niveau)
    (hPair : profileCharacterPair hp hf chars sigma J₀ =
      profileCharacterPair hp hf chars sigma' K₀) :
    Pinning hp hf chars sigma sigma' where
  target J hJ := by
    classical
    exact if J = J₀ then K₀ else Classical.choose hJ
  target_niveau J hJ := by
    classical
    by_cases h : J = J₀
    · subst J
      simpa using hNiveau
    · simpa [h] using (Classical.choose_spec hJ).1
  target_pair_eq J hJ := by
    classical
    by_cases h : J = J₀
    · subst J
      simpa using hPair
    · simpa [h] using (Classical.choose_spec hJ).2

/-- The prescribed target is selected at the distinguished profile. -/
theorem fixedProfilePinning_target {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (J₀ : Profile f)
    (hJ₀ : J₀ ∈ compatibleProfiles hp hf chars sigma sigma')
    (K₀ : Profile f) (hNiveau : J₀.niveau = K₀.niveau)
    (hPair : profileCharacterPair hp hf chars sigma J₀ =
      profileCharacterPair hp hf chars sigma' K₀) :
    (fixedProfilePinning J₀ K₀ hNiveau hPair).target J₀ hJ₀ = K₀ := by
  simp [fixedProfilePinning]

/-- An invertible `mu_j` preserves the ordered character pair at the empty
niveau-one profile. This is the character identity used when the manuscript
retains the same target profile while lowering the `j`-th carry. -/
theorem mu_emptyProfileCharacterPair_eq {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    (sigma : PhantomWeight p f) (j : ZMod f) (valid : sigma.MuValid j)
    (huj : sigma.u j = 1) (huj1 : sigma.u (j + 1) = 0) :
    profileCharacterPair hp hf chars (sigma.mu hf j valid) (.niveauOne ∅) =
      profileCharacterPair hp hf chars sigma (.niveauOne ∅) := by
  have hsucc : j + 1 ≠ j := by
    intro h
    have hone : (1 : ZMod f) ≠ 0 := by
      rw [Ne, ZMod.one_eq_zero_iff]
      omega
    apply hone
    calc
      (1 : ZMod f) = (j + 1) - j := by ring
      _ = 0 := by rw [h]; simp
  have hFull :
      niveauOneProfileSum hf (sigma.mu hf j valid) Set.univ =
        niveauOneProfileSum hf sigma Set.univ := by
    rw [← translationExponent_niveauOne_indicator hf
        (sigma.mu hf j valid) Set.univ,
      ← translationExponent_niveauOne_indicator hf sigma Set.univ]
    simp only [Profile.indicator, Profile.Contains, Profile.set,
      Set.mem_univ, if_true]
    norm_num only [Nat.cast_one, one_mul]
    have hfun :
        (fun i : ZMod f => ((sigma.mu hf j valid).u i : Int)) =
          (fun i => (sigma.u i : Int)) +
            (fun i => if i = j then (-1 : Int)
              else if i = j + 1 then (p : Int) else 0) := by
      funext i
      by_cases hij : i = j
      · subst i
        simp [PhantomWeight.mu, huj]
      · by_cases hij1 : i = j + 1
        · subst i
          simp [PhantomWeight.mu, hsucc, huj1]
        · simp [PhantomWeight.mu, hij, hij1]
    rw [hfun, translationExponent_add,
      PhantomWeight.translationExponent_adjacent]
    push_cast
    rw [inversePower_succ p f (by omega) hf j]
    ring
  have hExp :
      profileCharacterExponents hf (sigma.mu hf j valid) (.niveauOne ∅) =
        profileCharacterExponents hf sigma (.niveauOne ∅) := by
    change OrderedCharacterExponents.niveauOne
      (sigma.t +
        niveauOneProfileSum hf (sigma.mu hf j valid) ∅)
      (sigma.t +
        niveauOneProfileSum hf (sigma.mu hf j valid) (∅ : Set (ZMod f))ᶜ) =
      OrderedCharacterExponents.niveauOne
      (sigma.t + niveauOneProfileSum hf sigma ∅)
      (sigma.t + niveauOneProfileSum hf sigma (∅ : Set (ZMod f))ᶜ)
    rw [Set.compl_empty, hFull]
    simp [niveauOneProfileSum]
  calc
    profileCharacterPair hp hf chars (sigma.mu hf j valid) (.niveauOne ∅) =
        realizeOrderedCharacterExponents hp hf chars
          (profileCharacterExponents hf (sigma.mu hf j valid) (.niveauOne ∅)) :=
      profileCharacterPair_eq_realize_exponents hp hf chars _ _
    _ = realizeOrderedCharacterExponents hp hf chars
          (profileCharacterExponents hf sigma (.niveauOne ∅)) := congrArg _ hExp
    _ = profileCharacterPair hp hf chars sigma (.niveauOne ∅) :=
      (profileCharacterPair_eq_realize_exponents hp hf chars _ _).symm

/-- The unsigned target coordinate obtained by applying the empty-profile
carry equation at the successor of `j`. -/
theorem emptyCarry_targetCoordinate_eq_abs {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma') (j : ZMod f) :
    (sigma'.u (j + 1) : Int) =
      |(sigma.u (j + 1) : Int) + (p : Int) *
          pin.pinnedNiveauOneCarry ∅ hEmpty j -
        pin.pinnedNiveauOneCarry ∅ hEmpty (j + 1)| := by
  have hEquation := pin.pinnedNiveauOneCarry_spec ∅ hEmpty (j + 1)
  have hSigned :
      (Profile.niveauOne (pin.niveauOneTarget ∅ hEmpty)).sign (j + 1) *
          (sigma'.u (j + 1) : Int) =
        (sigma.u (j + 1) : Int) + (p : Int) *
            pin.pinnedNiveauOneCarry ∅ hEmpty j -
          pin.pinnedNiveauOneCarry ∅ hEmpty (j + 1) := by
    have hEquation' :
        (Profile.niveauOne (pin.niveauOneTarget ∅ hEmpty)).sign (j + 1) *
              (sigma'.u (j + 1) : Int) - (sigma.u (j + 1) : Int) =
            (p : Int) * pin.pinnedNiveauOneCarry ∅ hEmpty j -
              pin.pinnedNiveauOneCarry ∅ hEmpty (j + 1) := by
      simpa [niveauOneCarryInput, Profile.sign, Profile.indicator,
        Profile.Contains, Profile.set] using hEquation
    omega
  have hAbs := congrArg abs hSigned
  rw [abs_mul, Profile.abs_sign, one_mul,
    abs_of_nonneg (Int.natCast_nonneg _)] at hAbs
  exact hAbs

/-- The three empty-carry configurations excluded in the first paragraph of
the minimal-reductions lemma. -/
theorem emptyCarry_forbidden_patterns {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma') :
    (∀ j, pin.pinnedNiveauOneCarry ∅ hEmpty j ≠ 2) ∧
      (∀ j, pin.pinnedNiveauOneCarry ∅ hEmpty j = 1 →
        ¬ pin.pinnedNiveauOneCarry ∅ hEmpty (j + 1) < 0) ∧
      (∀ j, pin.pinnedNiveauOneCarry ∅ hEmpty j = -2 →
        ¬ 0 < pin.pinnedNiveauOneCarry ∅ hEmpty (j + 1)) := by
  let x := pin.pinnedNiveauOneCarry ∅ hEmpty
  have hCarry := pin.pinnedNiveauOneCarry_spec ∅ hEmpty
  have hInputBound : ∀ i,
      |niveauOneCarryInput sigma sigma' ∅ (pin.niveauOneTarget ∅ hEmpty) i| ≤
        2 * (p : Int) :=
    niveauOneCarryInput_abs_le sigma sigma' ∅ (pin.niveauOneTarget ∅ hEmpty)
  have hBoundThree : ∀ i, |x i| ≤ 3 :=
    carryEquation_abs_le_three hp3 (by omega) hInputBound hCarry
  have hSuccessor_le_two (j : ZMod f) (hj : x j = 2) : x (j + 1) ≤ 2 := by
    by_contra hnot
    have hSuccessor : x (j + 1) = 3 := by
      have hbounds := abs_le.mp (hBoundThree (j + 1))
      omega
    by_cases hpEq : p = 3
    · subst p
      have hAbsSuccessor : |x (j + 1)| = 3 := by
        rw [hSuccessor]
        norm_num
      have hRigid := carryEquation_abs_eq_three_rigid (by omega)
        hInputBound hCarry (j + 1) hAbsSuccessor
      have hj' : pin.pinnedNiveauOneCarry ∅ hEmpty j = 2 := by
        simpa only [x] using hj
      have hSuccessor' :
          pin.pinnedNiveauOneCarry ∅ hEmpty (j + 1) = 3 := by
        simpa only [x] using hSuccessor
      rcases hRigid with hPositive | hNegative
      · have := hPositive.1 j
        omega
      · have := hNegative.1 (j + 1)
        omega
    · have hp4 : 4 ≤ p := by omega
      have hBoundTwo : ∀ i, |x i| ≤ 2 :=
        carryEquation_abs_le_two hp4 (by omega) hInputBound hCarry
      have hbounds := abs_le.mp (hBoundTwo (j + 1))
      omega
  constructor
  · intro j hj
    have hAbs := pin.emptyCarry_targetCoordinate_eq_abs hEmpty j
    have hu := sigma.u_le (j + 1)
    have hu' := sigma'.u_le (j + 1)
    have huInt : (sigma.u (j + 1) : Int) ≤ (p : Int) := by
      exact_mod_cast hu
    have hu'Int : (sigma'.u (j + 1) : Int) ≤ (p : Int) := by
      exact_mod_cast hu'
    have hp3Int : (3 : Int) ≤ (p : Int) := by
      exact_mod_cast hp3
    have hxNext := hSuccessor_le_two j hj
    dsimp only [x] at hxNext
    rw [hj] at hAbs
    have hNonnegative :
        0 ≤ (sigma.u (j + 1) : Int) + (p : Int) * 2 -
          pin.pinnedNiveauOneCarry ∅ hEmpty (j + 1) := by
      omega
    rw [abs_of_nonneg hNonnegative] at hAbs
    omega
  constructor
  · intro j hj hNext
    have hAbs := pin.emptyCarry_targetCoordinate_eq_abs hEmpty j
    have hu' := sigma'.u_le (j + 1)
    have hu'Int : (sigma'.u (j + 1) : Int) ≤ (p : Int) := by
      exact_mod_cast hu'
    rw [hj] at hAbs
    simp only [mul_one] at hAbs
    have hNonnegative :
        0 ≤ (sigma.u (j + 1) : Int) + (p : Int) -
          pin.pinnedNiveauOneCarry ∅ hEmpty (j + 1) := by
      have huNonnegative : 0 ≤ (sigma.u (j + 1) : Int) :=
        Int.natCast_nonneg _
      omega
    rw [abs_of_nonneg hNonnegative] at hAbs
    omega
  · intro j hj hNext
    have hAbs := pin.emptyCarry_targetCoordinate_eq_abs hEmpty j
    have hu := sigma.u_le (j + 1)
    have hu' := sigma'.u_le (j + 1)
    have huInt : (sigma.u (j + 1) : Int) ≤ (p : Int) := by
      exact_mod_cast hu
    have hu'Int : (sigma'.u (j + 1) : Int) ≤ (p : Int) := by
      exact_mod_cast hu'
    have hp3Int : (3 : Int) ≤ (p : Int) := by
      exact_mod_cast hp3
    rw [hj] at hAbs
    have hNonpositive :
        (sigma.u (j + 1) : Int) + (p : Int) * (-2) -
          pin.pinnedNiveauOneCarry ∅ hEmpty (j + 1) ≤ 0 := by
      omega
    rw [abs_of_nonpos hNonpositive] at hAbs
    omega

/-- Minimality excludes an invertible `mu_j` at a positive empty carry. -/
theorem minimal_emptyCarry_excludes_invertible_mu
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hMinimal : pin.IsMinimal hEmpty) :
    ∀ j, sigma.u j = 1 → sigma.u (j + 1) = 0 →
      ¬ 0 < pin.pinnedNiveauOneCarry ∅ hEmpty j := by
  classical
  letI : NeZero f := ⟨by omega⟩
  intro j huj huj1 hxPositive
  let hmu : sigma.MuValid j := ⟨by omega, huj1⟩
  let tau := sigma.mu hf j hmu
  have hMuPair :
      profileCharacterPair hp hf chars tau (.niveauOne ∅) =
        profileCharacterPair hp hf chars sigma (.niveauOne ∅) := by
    exact mu_emptyProfileCharacterPair_eq sigma j hmu huj huj1
  have hTargetPair :
      profileCharacterPair hp hf chars tau (.niveauOne ∅) =
        profileCharacterPair hp hf chars sigma' (pin.target (.niveauOne ∅) hEmpty) :=
    hMuPair.trans (pin.target_pair_eq (.niveauOne ∅) hEmpty)
  have hTargetNiveau :
      (Profile.niveauOne (∅ : Set (ZMod f))).niveau =
        (pin.target (.niveauOne ∅) hEmpty).niveau :=
    pin.target_niveau (.niveauOne ∅) hEmpty
  have hTauEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars tau sigma' := by
    exact ⟨pin.target (.niveauOne ∅) hEmpty, hTargetNiveau, hTargetPair⟩
  let other : Pinning hp hf chars tau sigma' :=
    fixedProfilePinning (.niveauOne ∅) (pin.target (.niveauOne ∅) hEmpty)
      hTargetNiveau hTargetPair
  have hOtherCarrier :
      other.niveauOneTarget ∅ hTauEmpty = pin.niveauOneTarget ∅ hEmpty := by
    have hs := other.niveauOneTarget_spec ∅ hTauEmpty
    rw [fixedProfilePinning_target (.niveauOne ∅) hTauEmpty
      (pin.target (.niveauOne ∅) hEmpty) hTargetNiveau hTargetPair,
      pin.niveauOneTarget_spec] at hs
    injection hs with h
    exact h.symm
  let x := pin.pinnedNiveauOneCarry ∅ hEmpty
  let y : ZMod f → Int := fun i => if i = j then x i - 1 else x i
  change 0 < x j at hxPositive
  have hOldCarry := pin.pinnedNiveauOneCarry_spec ∅ hEmpty
  have hNewCarry : CarryEquation p
      (niveauOneCarryInput tau sigma' ∅ (pin.niveauOneTarget ∅ hEmpty)) y := by
    intro i
    have hold := hOldCarry i
    have hSelfPred : j - 1 ≠ j := by
      intro h
      have hone : (1 : ZMod f) ≠ 0 := by
        rw [Ne, ZMod.one_eq_zero_iff]
        omega
      apply hone
      calc
        (1 : ZMod f) = j - (j - 1) := by ring
        _ = 0 := by rw [h]; simp
    have hsucc : j + 1 ≠ j := by
      intro h
      have hone : (1 : ZMod f) ≠ 0 := by
        rw [Ne, ZMod.one_eq_zero_iff]
        omega
      apply hone
      calc
        (1 : ZMod f) = (j + 1) - j := by ring
        _ = 0 := by rw [h]; simp
    by_cases hij : i = j
    · subst i
      simp [y, x, tau, niveauOneCarryInput, Profile.sign,
        Profile.indicator, Profile.Contains, Profile.set, PhantomWeight.mu,
        hSelfPred, huj] at hold ⊢
      omega
    · by_cases hij1 : i = j + 1
      · subst i
        have hpred : j + 1 - 1 = j := by ring
        simp [y, x, tau, niveauOneCarryInput, Profile.sign,
          Profile.indicator, Profile.Contains, Profile.set, PhantomWeight.mu,
          hsucc, hpred, huj1] at hold ⊢
        ring_nf at hold ⊢
        omega
      · have hpred : i - 1 ≠ j := by
          intro h
          apply hij1
          calc
            i = (i - 1) + 1 := by ring
            _ = j + 1 := by rw [h]
        simp [y, x, tau, niveauOneCarryInput, Profile.sign,
          Profile.indicator, Profile.Contains, Profile.set, PhantomWeight.mu,
          hij, hij1, hpred] at hold ⊢
        exact hold
  have hOtherCarry := other.pinnedNiveauOneCarry_spec ∅ hTauEmpty
  rw [hOtherCarrier] at hOtherCarry
  have hyEq : y = other.pinnedNiveauOneCarry ∅ hTauEmpty :=
    carryEquation_unique hp (by omega) hNewCarry hOtherCarry
  have hStep : PhantomWeight.InvertibleStep (by omega) hf sigma tau :=
    Or.inl ⟨j, hmu, huj, rfl⟩
  have hForward : PhantomWeight.Equivalent (by omega) hf sigma tau :=
    Relation.EqvGen.rel _ _ hStep
  have hEquivalent : PhantomWeight.Equivalent (by omega) hf tau sigma :=
    (PhantomWeight.equivalent_isEquivalence (by omega) hf).symm hForward
  have hPointLe : ∀ i : ZMod f, Int.natAbs (y i) ≤ Int.natAbs (x i) := by
    intro i
    by_cases hi : i = j
    · subst i
      have hxNonnegative : 0 ≤ x j := by omega
      have hxSubNonnegative : 0 ≤ x j - 1 := by omega
      simp only [y, if_pos]
      have hInt : (x j - 1) ≤ x j := by omega
      have hCast :
          (Int.natAbs (x j - 1) : Int) ≤ (Int.natAbs (x j) : Int) := by
        simpa only [Int.natAbs_of_nonneg hxSubNonnegative,
          Int.natAbs_of_nonneg hxNonnegative] using hInt
      exact_mod_cast hCast
    · simp [y, hi]
  have hPointLt : Int.natAbs (y j) < Int.natAbs (x j) := by
    have hxNonnegative : 0 ≤ x j := by omega
    have hxSubNonnegative : 0 ≤ x j - 1 := by omega
    simp only [y, if_pos]
    have hInt : (x j - 1) < x j := by omega
    have hCast :
        (Int.natAbs (x j - 1) : Int) < (Int.natAbs (x j) : Int) := by
      simpa only [Int.natAbs_of_nonneg hxSubNonnegative,
        Int.natAbs_of_nonneg hxNonnegative] using hInt
    exact_mod_cast hCast
  have hSumLt :
      (∑ i : ZMod f, Int.natAbs (y i)) <
        ∑ i : ZMod f, Int.natAbs (x i) :=
    Finset.sum_lt_sum (fun i _hi => hPointLe i)
      ⟨j, Finset.mem_univ j, hPointLt⟩
  have hMinimalCost := hMinimal tau hEquivalent other hTauEmpty
  unfold emptyCarryCost at hMinimalCost
  rw [← hyEq] at hMinimalCost
  exact (not_lt_of_ge hMinimalCost) hSumLt

/-- Minimality excludes an invertible `nu_j` at a negative empty carry. -/
theorem minimal_emptyCarry_excludes_invertible_nu
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hMinimal : pin.IsMinimal hEmpty) :
    ∀ j, sigma.u j = 0 → sigma.u (j + 1) = p →
      ¬ pin.pinnedNiveauOneCarry ∅ hEmpty j < 0 := by
  classical
  letI : NeZero f := ⟨by omega⟩
  intro j huj huj1 hxNegative
  rcases PhantomWeight.mu_nu_inverse (by omega) hf sigma j huj huj1 with
    ⟨hnu, hmu, hInverse⟩
  let tau := sigma.nu (by omega) hf j hnu
  have hsucc : j + 1 ≠ j := by
    intro h
    have hone : (1 : ZMod f) ≠ 0 := by
      rw [Ne, ZMod.one_eq_zero_iff]
      omega
    apply hone
    calc
      (1 : ZMod f) = (j + 1) - j := by ring
      _ = 0 := by rw [h]; simp
  have hTauJ : tau.u j = 1 := by
    simp [tau, PhantomWeight.nu, huj]
  have hTauJ1 : tau.u (j + 1) = 0 := by
    simp [tau, PhantomWeight.nu, hsucc, huj1]
  have hMuPair :
      profileCharacterPair hp hf chars (tau.mu hf j hmu) (.niveauOne ∅) =
        profileCharacterPair hp hf chars tau (.niveauOne ∅) :=
    mu_emptyProfileCharacterPair_eq tau j hmu hTauJ hTauJ1
  have hTauPair :
      profileCharacterPair hp hf chars tau (.niveauOne ∅) =
        profileCharacterPair hp hf chars sigma (.niveauOne ∅) := by
    rw [hInverse] at hMuPair
    exact hMuPair.symm
  have hTargetPair :
      profileCharacterPair hp hf chars tau (.niveauOne ∅) =
        profileCharacterPair hp hf chars sigma' (pin.target (.niveauOne ∅) hEmpty) :=
    hTauPair.trans (pin.target_pair_eq (.niveauOne ∅) hEmpty)
  have hTargetNiveau :
      (Profile.niveauOne (∅ : Set (ZMod f))).niveau =
        (pin.target (.niveauOne ∅) hEmpty).niveau :=
    pin.target_niveau (.niveauOne ∅) hEmpty
  have hTauEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars tau sigma' := by
    exact ⟨pin.target (.niveauOne ∅) hEmpty, hTargetNiveau, hTargetPair⟩
  let other : Pinning hp hf chars tau sigma' :=
    fixedProfilePinning (.niveauOne ∅) (pin.target (.niveauOne ∅) hEmpty)
      hTargetNiveau hTargetPair
  have hOtherCarrier :
      other.niveauOneTarget ∅ hTauEmpty = pin.niveauOneTarget ∅ hEmpty := by
    have hs := other.niveauOneTarget_spec ∅ hTauEmpty
    rw [fixedProfilePinning_target (.niveauOne ∅) hTauEmpty
      (pin.target (.niveauOne ∅) hEmpty) hTargetNiveau hTargetPair,
      pin.niveauOneTarget_spec] at hs
    injection hs with h
    exact h.symm
  let x := pin.pinnedNiveauOneCarry ∅ hEmpty
  let y : ZMod f → Int := fun i => if i = j then x i + 1 else x i
  change x j < 0 at hxNegative
  have hOldCarry := pin.pinnedNiveauOneCarry_spec ∅ hEmpty
  have hNewCarry : CarryEquation p
      (niveauOneCarryInput tau sigma' ∅ (pin.niveauOneTarget ∅ hEmpty)) y := by
    intro i
    have hold := hOldCarry i
    have hSelfPred : j - 1 ≠ j := by
      intro h
      have hone : (1 : ZMod f) ≠ 0 := by
        rw [Ne, ZMod.one_eq_zero_iff]
        omega
      apply hone
      calc
        (1 : ZMod f) = j - (j - 1) := by ring
        _ = 0 := by rw [h]; simp
    by_cases hij : i = j
    · subst i
      simp [y, x, tau, niveauOneCarryInput, Profile.sign,
        Profile.indicator, Profile.Contains, Profile.set, PhantomWeight.nu,
        hSelfPred, huj] at hold ⊢
      omega
    · by_cases hij1 : i = j + 1
      · subst i
        have hpred : j + 1 - 1 = j := by ring
        simp [y, x, tau, niveauOneCarryInput, Profile.sign,
          Profile.indicator, Profile.Contains, Profile.set, PhantomWeight.nu,
          hsucc, hpred, huj1] at hold ⊢
        ring_nf at hold ⊢
        omega
      · have hpred : i - 1 ≠ j := by
          intro h
          apply hij1
          calc
            i = (i - 1) + 1 := by ring
            _ = j + 1 := by rw [h]
        simp [y, x, tau, niveauOneCarryInput, Profile.sign,
          Profile.indicator, Profile.Contains, Profile.set, PhantomWeight.nu,
          hij, hij1, hpred] at hold ⊢
        exact hold
  have hOtherCarry := other.pinnedNiveauOneCarry_spec ∅ hTauEmpty
  rw [hOtherCarrier] at hOtherCarry
  have hyEq : y = other.pinnedNiveauOneCarry ∅ hTauEmpty :=
    carryEquation_unique hp (by omega) hNewCarry hOtherCarry
  have hStep : PhantomWeight.InvertibleStep (by omega) hf sigma tau :=
    Or.inr ⟨j, hnu, huj1, rfl⟩
  have hForward : PhantomWeight.Equivalent (by omega) hf sigma tau :=
    Relation.EqvGen.rel _ _ hStep
  have hEquivalent : PhantomWeight.Equivalent (by omega) hf tau sigma :=
    (PhantomWeight.equivalent_isEquivalence (by omega) hf).symm hForward
  have hPointLe : ∀ i : ZMod f, Int.natAbs (y i) ≤ Int.natAbs (x i) := by
    intro i
    by_cases hi : i = j
    · subst i
      have hxNonpositive : x j ≤ 0 := by omega
      have hxAddNonpositive : x j + 1 ≤ 0 := by omega
      simp only [y, if_pos]
      have hInt : -(x j + 1) ≤ -x j := by omega
      have hCast :
          (Int.natAbs (x j + 1) : Int) ≤ (Int.natAbs (x j) : Int) := by
        simpa only [Int.ofNat_natAbs_of_nonpos hxAddNonpositive,
          Int.ofNat_natAbs_of_nonpos hxNonpositive] using hInt
      exact_mod_cast hCast
    · simp [y, hi]
  have hPointLt : Int.natAbs (y j) < Int.natAbs (x j) := by
    have hxNonpositive : x j ≤ 0 := by omega
    have hxAddNonpositive : x j + 1 ≤ 0 := by omega
    simp only [y, if_pos]
    have hInt : -(x j + 1) < -x j := by omega
    have hCast :
        (Int.natAbs (x j + 1) : Int) < (Int.natAbs (x j) : Int) := by
      simpa only [Int.ofNat_natAbs_of_nonpos hxAddNonpositive,
        Int.ofNat_natAbs_of_nonpos hxNonpositive] using hInt
    exact_mod_cast hCast
  have hSumLt :
      (∑ i : ZMod f, Int.natAbs (y i)) <
        ∑ i : ZMod f, Int.natAbs (x i) :=
    Finset.sum_lt_sum (fun i _hi => hPointLe i)
      ⟨j, Finset.mem_univ j, hPointLt⟩
  have hMinimalCost := hMinimal tau hEquivalent other hTauEmpty
  unfold emptyCarryCost at hMinimalCost
  rw [← hyEq] at hMinimalCost
  exact (not_lt_of_ge hMinimalCost) hSumLt

/-- The complete minimal-reductions lemma: the three unconditional forbidden
carry patterns and the two additional exclusions supplied by minimality. -/
-- KLSposet.Pinning.emptyCarry_minimal_reductions formalizes \label{lem:minimal-reductions} in poset.tex.
theorem emptyCarry_minimal_reductions
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hMinimal : pin.IsMinimal hEmpty) :
    (∀ j, pin.pinnedNiveauOneCarry ∅ hEmpty j ≠ 2) ∧
      (∀ j, pin.pinnedNiveauOneCarry ∅ hEmpty j = 1 →
        ¬ pin.pinnedNiveauOneCarry ∅ hEmpty (j + 1) < 0) ∧
      (∀ j, pin.pinnedNiveauOneCarry ∅ hEmpty j = -2 →
        ¬ 0 < pin.pinnedNiveauOneCarry ∅ hEmpty (j + 1)) ∧
      (∀ j, sigma.u j = 1 → sigma.u (j + 1) = 0 →
        ¬ 0 < pin.pinnedNiveauOneCarry ∅ hEmpty j) ∧
      (∀ j, sigma.u j = 0 → sigma.u (j + 1) = p →
        ¬ pin.pinnedNiveauOneCarry ∅ hEmpty j < 0) := by
  have _hContainment := hsubset
  rcases pin.emptyCarry_forbidden_patterns hp3 hEmpty with ⟨hTwo, hOne, hNegTwo⟩
  exact ⟨hTwo, hOne, hNegTwo,
    pin.minimal_emptyCarry_excludes_invertible_mu hEmpty hMinimal,
    pin.minimal_emptyCarry_excludes_invertible_nu hEmpty hMinimal⟩

/-- In the everywhere-positive carry case, the source and target are exactly
the unramified/critical or Barsotti--Tate/Steinberg constant pair. This is the
first case of the manuscript's preliminary reductions. -/
-- KLSposet.Pinning.positiveCarry_classification formalizes \label{thm:preliminaries} in poset.tex.
theorem positiveCarry_classification
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hMinimal : pin.IsMinimal hEmpty)
    (hPositive : ∀ i, 0 < pin.pinnedNiveauOneCarry ∅ hEmpty i) :
    ∃ t : ZMod (p ^ f - 1),
      (sigma = PhantomWeight.unramified p f t ∧
          sigma' = PhantomWeight.critical p f t) ∨
        (sigma = PhantomWeight.barsottiTate p f (by omega) t ∧
          sigma' = PhantomWeight.steinberg p f t) := by
  classical
  rcases pin.emptyCarry_minimal_reductions hp3 hsubset hEmpty hMinimal with
    ⟨hNoTwo, _hNoPositiveToNegative, _hNoNegativeToPositive,
      hNoInvertibleMu, _hNoInvertibleNu⟩
  have hBound : ∀ i, |pin.pinnedNiveauOneCarry ∅ hEmpty i| ≤ 2 := by
    rcases pin.pinnedNiveauOneCarry_bound_or_exception hp3 ∅ hEmpty with
      hBound | hExceptional
    · exact hBound
    · rcases hExceptional with ⟨rfl, hu, hu', ht⟩
      exact False.elim
        ((exceptionalSemisimpleCharacterSets_incomparable hf chars
          sigma sigma' hu hu' ht).1 hsubset)
  have hCarryOne : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i = 1 := by
    intro i
    have hiBound := abs_le.mp (hBound i)
    have hiPositive := hPositive i
    have hiNotTwo := hNoTwo i
    omega
  have hCarry := pin.pinnedNiveauOneCarry_spec ∅ hEmpty
  have hTargetNotMem : ∀ i, i ∉ pin.niveauOneTarget ∅ hEmpty := by
    intro i hi
    have hiEquation := hCarry i
    rw [hCarryOne (i - 1), hCarryOne i] at hiEquation
    simp [niveauOneCarryInput, Profile.sign, Profile.indicator,
      Profile.Contains, Profile.set, hi] at hiEquation
    have hu := sigma.u_le i
    have hu' := sigma'.u_le i
    have huInt : (sigma.u i : Int) ≤ (p : Int) := by exact_mod_cast hu
    have hu'Int : (sigma'.u i : Int) ≤ (p : Int) := by exact_mod_cast hu'
    omega
  have hCoordinateEquation : ∀ i,
      (sigma'.u i : Int) - (sigma.u i : Int) = (p : Int) - 1 := by
    intro i
    have hiEquation := hCarry i
    rw [hCarryOne (i - 1), hCarryOne i] at hiEquation
    simp [niveauOneCarryInput, Profile.sign, Profile.indicator,
      Profile.Contains, Profile.set, hTargetNotMem i] at hiEquation
    omega
  have hSourceCases : ∀ i, sigma.u i = 0 ∨ sigma.u i = 1 := by
    intro i
    have hiEquation := hCoordinateEquation i
    have hu' := sigma'.u_le i
    have hu'Int : (sigma'.u i : Int) ≤ (p : Int) := by exact_mod_cast hu'
    omega
  have hNoOneToZero : ∀ j, ¬(sigma.u j = 1 ∧ sigma.u (j + 1) = 0) := by
    intro j hLocal
    exact hNoInvertibleMu j hLocal.1 hLocal.2 (hPositive j)
  have hTargetEmpty : pin.niveauOneTarget ∅ hEmpty = ∅ := by
    ext i
    simp [hTargetNotMem i]
  have hPair :
      profileCharacterPair hp hf chars sigma (.niveauOne ∅) =
        profileCharacterPair hp hf chars sigma' (.niveauOne ∅) := by
    have hPair' := pin.target_pair_eq (.niveauOne (∅ : Set (ZMod f))) hEmpty
    rw [pin.niveauOneTarget_spec ∅ hEmpty, hTargetEmpty] at hPair'
    exact hPair'
  have htDifference : sigma'.t - sigma.t = 0 := by
    have hCongruence := niveauOneProfileSum_congr_left_of_pair_eq hp hf chars
      sigma sigma' ∅ ∅ hPair
    simpa [niveauOneProfileSum] using hCongruence.symm
  have ht : sigma'.t = sigma.t := sub_eq_zero.mp htDifference
  by_cases hAllZero : ∀ i, sigma.u i = 0
  · refine ⟨sigma.t, Or.inl ⟨?_, ?_⟩⟩
    · apply PhantomWeight.ext
      · funext i
        simp [PhantomWeight.unramified, PhantomWeight.constantWeight, hAllZero i]
      · rfl
    · apply PhantomWeight.ext
      · funext i
        have hiEquation := hCoordinateEquation i
        have hiZero := hAllZero i
        simp only [PhantomWeight.critical, PhantomWeight.constantWeight]
        omega
      · exact ht
  · have hAllOne : ∀ i, sigma.u i = 1 := by
      by_contra hNotAllOne
      push_neg at hNotAllOne
      rcases hNotAllOne with ⟨i, hiNotOne⟩
      have hiZero : sigma.u i = 0 := (hSourceCases i).resolve_right hiNotOne
      have hSomeOne : ∃ k, sigma.u k = 1 := by
        push_neg at hAllZero
        rcases hAllZero with ⟨k, hkNotZero⟩
        exact ⟨k, (hSourceCases k).resolve_left hkNotZero⟩
      have hBoundary := exists_cyclic_predicate_boundary (by omega)
        (fun k : ZMod f => sigma.u k = 0) ⟨i, hiZero⟩ (by
          intro hall
          rcases hSomeOne with ⟨k, hk⟩
          rw [hall k] at hk
          omega)
      rcases hBoundary with ⟨j, hjPrev, hj⟩
      have hjPrevOne : sigma.u (j - 1) = 1 :=
        (hSourceCases (j - 1)).resolve_left hjPrev
      apply hNoOneToZero (j - 1)
      constructor
      · exact hjPrevOne
      · simpa only [sub_add_cancel] using hj
    refine ⟨sigma.t, Or.inr ⟨?_, ?_⟩⟩
    · apply PhantomWeight.ext
      · funext i
        simp [PhantomWeight.barsottiTate, PhantomWeight.constantWeight, hAllOne i]
      · rfl
    · apply PhantomWeight.ext
      · funext i
        have hiEquation := hCoordinateEquation i
        have hiOne := hAllOne i
        simp only [PhantomWeight.steinberg, PhantomWeight.constantWeight]
        omega
      · exact ht

/-- At a nonpositive-to-positive boundary, the positive carry string has a
least end and every following source coordinate through that end vanishes.
The natural number `length` represents the manuscript's integer difference
`j' - j`. -/
-- KLSposet.Pinning.positiveBoundary_zeroString formalizes \label{thm:preliminaries} in poset.tex.
theorem positiveBoundary_zeroString
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hMinimal : pin.IsMinimal hEmpty) (j : ZMod f)
    (hPrev : pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) ≤ 0)
    (hCurrent : 0 < pin.pinnedNiveauOneCarry ∅ hEmpty j) :
    ∃ length : Nat,
      (∀ k : Nat, k ≤ length →
        0 < pin.pinnedNiveauOneCarry ∅ hEmpty (j + (k : ZMod f))) ∧
      pin.pinnedNiveauOneCarry ∅ hEmpty
        (j + ((length + 1 : Nat) : ZMod f)) = 0 ∧
      ∀ k : Nat, 1 ≤ k → k ≤ length + 1 →
        sigma.u (j + (k : ZMod f)) = 0 := by
  classical
  letI : NeZero f := ⟨by omega⟩
  let x := pin.pinnedNiveauOneCarry ∅ hEmpty
  change x (j - 1) ≤ 0 at hPrev
  change 0 < x j at hCurrent
  change ∃ length : Nat,
    (∀ k : Nat, k ≤ length → 0 < x (j + (k : ZMod f))) ∧
      x (j + ((length + 1 : Nat) : ZMod f)) = 0 ∧
      ∀ k : Nat, 1 ≤ k → k ≤ length + 1 →
        sigma.u (j + (k : ZMod f)) = 0
  have hLastCast : ((f - 1 : Nat) : ZMod f) = -1 := by
    have hfSplit : f = (f - 1) + 1 := by omega
    have hCast := congrArg (fun n : Nat => (n : ZMod f)) hfSplit
    simp only [Nat.cast_add, Nat.cast_one] at hCast
    calc
      ((f - 1 : Nat) : ZMod f) = (f : ZMod f) - 1 := by rw [hCast]; ring
      _ = 0 - 1 := by rw [ZMod.natCast_self]
      _ = -1 := by ring
  let Exit : Nat → Prop := fun m =>
    1 ≤ m ∧ x (j + (m : ZMod f)) ≤ 0
  have hExit : ∃ m : Nat, Exit m := by
    refine ⟨f - 1, by omega, ?_⟩
    simpa only [hLastCast, sub_eq_add_neg] using hPrev
  let length := Nat.find hExit - 1
  have hFind := Nat.find_spec hExit
  have hFindPositive : 1 ≤ Nat.find hExit := hFind.1
  have hLengthEnd : length + 1 = Nat.find hExit := by
    dsimp only [length]
    omega
  have hRunPositive : ∀ k : Nat, k ≤ length →
      0 < x (j + (k : ZMod f)) := by
    intro k hk
    by_contra hnot
    have hkNonpositive : x (j + (k : ZMod f)) ≤ 0 := by omega
    by_cases hkZero : k = 0
    · subst k
      exact hnot (by simpa using hCurrent)
    · have hkPositive : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hkZero
      have hFindLe : Nat.find hExit ≤ k :=
        Nat.find_min' hExit ⟨hkPositive, hkNonpositive⟩
      dsimp only [length] at hk
      omega
  rcases pin.emptyCarry_minimal_reductions hp3 hsubset hEmpty hMinimal with
    ⟨hNoTwo, hNoPositiveToNegative, _hNoNegativeToPositive,
      hNoInvertibleMu, _hNoInvertibleNu⟩
  have hBound : ∀ i, |x i| ≤ 2 := by
    rcases pin.pinnedNiveauOneCarry_bound_or_exception hp3 ∅ hEmpty with
      hSharp | hExceptional
    · simpa only [x] using hSharp
    · rcases hExceptional with ⟨rfl, hu, hu', ht⟩
      exact False.elim
        ((exceptionalSemisimpleCharacterSets_incomparable hf chars
          sigma sigma' hu hu' ht).1 hsubset)
  have hRunOne : ∀ k : Nat, k ≤ length →
      x (j + (k : ZMod f)) = 1 := by
    intro k hk
    have hbounds := abs_le.mp (hBound (j + (k : ZMod f)))
    have hpositive := hRunPositive k hk
    have hnotTwo := hNoTwo (j + (k : ZMod f))
    change x (j + (k : ZMod f)) ≠ 2 at hnotTwo
    omega
  have hEndNonpositive :
      x (j + ((length + 1 : Nat) : ZMod f)) ≤ 0 := by
    have hLengthEndCast :
        ((length + 1 : Nat) : ZMod f) = (Nat.find hExit : ZMod f) :=
      congrArg (fun n : Nat => (n : ZMod f)) hLengthEnd
    rw [hLengthEndCast]
    exact hFind.2
  have hSuccessorIndex :
      (j + (length : ZMod f)) + 1 =
        j + ((length + 1 : Nat) : ZMod f) := by
    push_cast
    ring
  have hEndZero : x (j + ((length + 1 : Nat) : ZMod f)) = 0 := by
    have hNotNegative := hNoPositiveToNegative (j + (length : ZMod f))
      (hRunOne length le_rfl)
    change ¬x ((j + (length : ZMod f)) + 1) < 0 at hNotNegative
    rw [hSuccessorIndex] at hNotNegative
    omega
  have hEndSourceZero :
      sigma.u (j + ((length + 1 : Nat) : ZMod f)) = 0 := by
    have hAbs := pin.emptyCarry_targetCoordinate_eq_abs hEmpty
      (j + (length : ZMod f))
    change (sigma'.u ((j + (length : ZMod f)) + 1) : Int) =
      |(sigma.u ((j + (length : ZMod f)) + 1) : Int) +
          (p : Int) * x (j + (length : ZMod f)) -
        x ((j + (length : ZMod f)) + 1)| at hAbs
    rw [hSuccessorIndex, hRunOne length le_rfl, hEndZero] at hAbs
    simp only [mul_one, sub_zero] at hAbs
    rw [abs_of_nonneg (by positivity)] at hAbs
    have hu' := sigma'.u_le (j + ((length + 1 : Nat) : ZMod f))
    have hu'Int :
        (sigma'.u (j + ((length + 1 : Nat) : ZMod f)) : Int) ≤
          (p : Int) := by
      exact_mod_cast hu'
    omega
  have hSourceCases : ∀ k : Nat, 1 ≤ k → k ≤ length →
      sigma.u (j + (k : ZMod f)) = 0 ∨
        sigma.u (j + (k : ZMod f)) = 1 := by
    intro k hkPositive hkLength
    have hkSplit : k = (k - 1) + 1 := by omega
    have hIndex :
        (j + ((k - 1 : Nat) : ZMod f)) + 1 = j + (k : ZMod f) := by
      rw [hkSplit]
      push_cast
      ring
    have hAbs := pin.emptyCarry_targetCoordinate_eq_abs hEmpty
      (j + ((k - 1 : Nat) : ZMod f))
    change (sigma'.u ((j + ((k - 1 : Nat) : ZMod f)) + 1) : Int) =
      |(sigma.u ((j + ((k - 1 : Nat) : ZMod f)) + 1) : Int) +
          (p : Int) * x (j + ((k - 1 : Nat) : ZMod f)) -
            x ((j + ((k - 1 : Nat) : ZMod f)) + 1)| at hAbs
    rw [hIndex, hRunOne (k - 1) (by omega), hRunOne k hkLength] at hAbs
    simp only [mul_one] at hAbs
    have hAbsNonnegative :
        0 ≤ (sigma.u (j + (k : ZMod f)) : Int) + (p : Int) - 1 := by
      have hpInt : (1 : Int) ≤ p := by
        exact_mod_cast (show 1 ≤ p by omega)
      have huNonnegative :
          0 ≤ (sigma.u (j + (k : ZMod f)) : Int) := Int.natCast_nonneg _
      omega
    rw [abs_of_nonneg hAbsNonnegative] at hAbs
    have hu' := sigma'.u_le (j + (k : ZMod f))
    have hu'Int : (sigma'.u (j + (k : ZMod f)) : Int) ≤ (p : Int) := by
      exact_mod_cast hu'
    omega
  have hBackwardStep : ∀ k : Nat, 1 ≤ k → k < length + 1 →
      sigma.u (j + ((k + 1 : Nat) : ZMod f)) = 0 →
        sigma.u (j + (k : ZMod f)) = 0 := by
    intro k hkPositive hkLength hSuccessorZero
    rcases hSourceCases k hkPositive (by omega) with hZero | hOne
    · exact hZero
    · exfalso
      have hIndex :
          (j + (k : ZMod f)) + 1 =
            j + ((k + 1 : Nat) : ZMod f) := by
        push_cast
        ring
      have hNoLocal := hNoInvertibleMu (j + (k : ZMod f)) hOne
        (by simpa only [hIndex] using hSuccessorZero)
      apply hNoLocal
      exact hRunPositive k (by omega)
  refine ⟨length, hRunPositive, hEndZero, ?_⟩
  intro k hkPositive hkLength
  exact Nat.decreasingInduction' (m := k) (n := length + 1)
    (fun r hr hkr ih => hBackwardStep r (le_trans hkPositive hkr) hr ih)
    hkLength hEndSourceZero

/-- At the initial index of the singleton niveau-one profile, the normalized
pointwise alternative is exactly the displayed alternative `eq:Nb`. -/
-- KLSposet.Pinning.negativeBoundary_singleton_alternative formalizes \label{eq:Nb} in poset.tex.
theorem negativeBoundary_singleton_alternative
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma') (j : ZMod f)
    (hSingleton : Profile.niveauOne ({j} : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma') :
    ((p : Int) * pin.pairedCarrySum hEmpty (.niveauOne {j}) hSingleton (j - 1) =
        pin.pairedCarrySum hEmpty (.niveauOne {j}) hSingleton j) ∨
      ((sigma.u j : Int) =
        (p : Int) *
            pin.pairedCarryDifference hEmpty (.niveauOne {j}) hSingleton (j - 1) -
          pin.pairedCarryDifference hEmpty (.niveauOne {j}) hSingleton j) := by
  exact
    (pin.niveauOnePairedCarryAlternative_normalized hEmpty {j} hSingleton j).1
      (Set.mem_singleton j)

/-- At a zero-to-negative empty-carry boundary, the target sign at the
negative index is positive. The carry equation then gives the target
coordinate and the source-coordinate upper bound used in case (N.b). -/
theorem negativeBoundary_emptyCarry_coordinate
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma') (j : ZMod f)
    (hPrev : pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) = 0)
    (hCurrent : pin.pinnedNiveauOneCarry ∅ hEmpty j < 0) :
    j ∉ pin.niveauOneTarget ∅ hEmpty ∧
      (sigma'.u j : Int) =
        (sigma.u j : Int) - pin.pinnedNiveauOneCarry ∅ hEmpty j ∧
      (sigma.u j : Int) ≤
        (p : Int) + pin.pinnedNiveauOneCarry ∅ hEmpty j := by
  have hEquation := pin.pinnedNiveauOneCarry_spec ∅ hEmpty j
  have hu' := sigma'.u_le j
  have hu'Int : (sigma'.u j : Int) ≤ (p : Int) := by
    exact_mod_cast hu'
  by_cases hjTarget : j ∈ pin.niveauOneTarget ∅ hEmpty
  · simp [niveauOneCarryInput, Profile.sign, Profile.indicator,
      Profile.Contains, Profile.set, hjTarget, hPrev] at hEquation
    have huNonnegative : (0 : Int) ≤ sigma.u j := by positivity
    have hu'Nonnegative : (0 : Int) ≤ sigma'.u j := by positivity
    omega
  · refine ⟨hjTarget, ?_, ?_⟩
    · simp [niveauOneCarryInput, Profile.sign, Profile.indicator,
        Profile.Contains, Profile.set, hjTarget, hPrev] at hEquation
      omega
    · simp [niveauOneCarryInput, Profile.sign, Profile.indicator,
        Profile.Contains, Profile.set, hjTarget, hPrev] at hEquation
      omega

/-- For the singleton profile in the positive-coordinate branch of case
(N.b), the paired difference at the boundary equals the negated base carry
and the paired sum vanishes. This is the deduction immediately following
`eq:Nb` in the manuscript. -/
theorem negativeBoundary_singleton_local_consequences
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma') (j : ZMod f)
    (hSingleton : Profile.niveauOne ({j} : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hPrev : pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) = 0)
    (hCurrent : pin.pinnedNiveauOneCarry ∅ hEmpty j < 0)
    (huPositive : 0 < sigma.u j) :
    pin.pairedCarryDifference hEmpty (.niveauOne {j}) hSingleton j =
        -pin.pinnedNiveauOneCarry ∅ hEmpty j ∧
      pin.pairedCarrySum hEmpty (.niveauOne {j}) hSingleton j = 0 := by
  let sPrev :=
    pin.pairedCarrySum hEmpty (.niveauOne {j}) hSingleton (j - 1)
  let sAt := pin.pairedCarrySum hEmpty (.niveauOne {j}) hSingleton j
  let dPrev :=
    pin.pairedCarryDifference hEmpty (.niveauOne {j}) hSingleton (j - 1)
  let dAt := pin.pairedCarryDifference hEmpty (.niveauOne {j}) hSingleton j
  let xAt := pin.pinnedNiveauOneCarry ∅ hEmpty j
  change xAt < 0 at hCurrent
  have hBounds :=
    (pin.pairedCarry_bounds_or_exception hp3 hEmpty (.niveauOne {j}) hSingleton).resolve_right
      hNotExceptional
  have hsPrevBound : |sPrev| ≤ 2 := hBounds.1 (j - 1)
  have hsAtBound : |sAt| ≤ 2 := hBounds.1 j
  have hdPrevBound : |dPrev| ≤ 2 := hBounds.2 (j - 1)
  have hdAtBound : |dAt| ≤ 2 := hBounds.2 j
  have hSigns := pin.pairedCarry_sign_of_base_negative_of_not_exception hp3
    hNotExceptional hEmpty (.niveauOne {j}) hSingleton j (by
      simpa only [baseCarryAt] using hCurrent)
  have hsAtNonpositive : sAt ≤ 0 := by simpa only [sAt] using hSigns.1
  have hdAtNonnegative : 0 ≤ dAt := by simpa only [dAt] using hSigns.2
  have hDoubleSum := pin.two_mul_pairedCarrySum hEmpty
    (.niveauOne {j}) hSingleton j
  have hDoubleDifference := pin.two_mul_pairedCarryDifference hEmpty
    (.niveauOne {j}) hSingleton j
  simp only [sameNiveauCarry, baseCarryAt]
    at hDoubleSum hDoubleDifference
  have hRelation : sAt - dAt = xAt := by
    dsimp only [sAt, dAt, xAt]
    omega
  have huUpper :=
    (pin.negativeBoundary_emptyCarry_coordinate hEmpty j hPrev hCurrent).2.2
  change (sigma.u j : Int) ≤ (p : Int) + xAt at huUpper
  have hAlternative :=
    pin.negativeBoundary_singleton_alternative hEmpty j hSingleton
  change (p : Int) * sPrev = sAt ∨
    (sigma.u j : Int) = (p : Int) * dPrev - dAt at hAlternative
  rcases hAlternative with hSumRecurrence | hDifferenceEquation
  · have hZero :=
      boundedHomogeneousPair_eq_zero hp3 hsPrevBound hsAtBound hSumRecurrence
    have hsAtZero : sAt = 0 := hZero.2
    have hdAtEq : dAt = -xAt := by omega
    exact ⟨by simpa only [dAt, xAt] using hdAtEq,
      by simpa only [sAt] using hsAtZero⟩
  · rcases abs_le.mp hdPrevBound with ⟨hdPrevLower, hdPrevUpper⟩
    rcases abs_le.mp hdAtBound with ⟨hdAtLower, hdAtUpper⟩
    have huPositiveInt : (0 : Int) < sigma.u j := by exact_mod_cast huPositive
    have hdPrevEq : dPrev = 1 := by
      interval_cases dPrev <;> omega
    rw [hdPrevEq, mul_one] at hDifferenceEquation
    have hdLower : -xAt ≤ dAt := by omega
    have hdUpper : dAt ≤ -xAt := by omega
    have hdAtEq : dAt = -xAt := le_antisymm hdUpper hdLower
    have hsAtZero : sAt = 0 := by omega
    exact ⟨by simpa only [dAt, xAt] using hdAtEq,
      by simpa only [sAt] using hsAtZero⟩

/-- The normalized alternative at the successor of the singleton-profile
boundary, after substituting `d_j = -x_j` and `s_j = 0`. -/
theorem negativeBoundary_singleton_successor_alternative
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma') (j : ZMod f)
    (hSingleton : Profile.niveauOne ({j} : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hDifferenceAt :
      pin.pairedCarryDifference hEmpty (.niveauOne {j}) hSingleton j =
        -pin.pinnedNiveauOneCarry ∅ hEmpty j)
    (hSumAt : pin.pairedCarrySum hEmpty (.niveauOne {j}) hSingleton j = 0) :
    ((sigma.u (j + 1) : Int) =
        pin.pairedCarrySum hEmpty (.niveauOne {j}) hSingleton (j + 1)) ∨
      (pin.pairedCarryDifference hEmpty (.niveauOne {j}) hSingleton (j + 1) =
        -(p : Int) * pin.pinnedNiveauOneCarry ∅ hEmpty j) := by
  have hsucc : j + 1 ≠ j := by
    intro h
    have hone : (1 : ZMod f) ≠ 0 := by
      rw [Ne, ZMod.one_eq_zero_iff]
      omega
    apply hone
    calc
      (1 : ZMod f) = (j + 1) - j := by ring
      _ = 0 := by rw [h]; simp
  have hNotMem : j + 1 ∉ ({j} : Set (ZMod f)) := by
    simpa only [Set.mem_singleton_iff] using hsucc
  rcases
      (pin.niveauOnePairedCarryAlternative_normalized hEmpty {j} hSingleton
        (j + 1)).2 hNotMem with hSum | hDifference
  · left
    have hIndex : j + 1 - 1 = j := by ring
    rw [hIndex, hSumAt] at hSum
    omega
  · right
    have hIndex : j + 1 - 1 = j := by ring
    rw [hIndex, hDifferenceAt] at hDifference
    calc
      pin.pairedCarryDifference hEmpty (.niveauOne {j}) hSingleton (j + 1) =
          (p : Int) * -pin.pinnedNiveauOneCarry ∅ hEmpty j :=
        hDifference.symm
      _ = -(p : Int) * pin.pinnedNiveauOneCarry ∅ hEmpty j := by ring

/-- If the successor source coordinate were positive in the singleton-profile
configuration, then the successor base carry would vanish and the source
coordinate, paired sum, and paired difference would all equal one. -/
theorem negativeBoundary_singleton_successor_positive
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma') (j : ZMod f)
    (hSingleton : Profile.niveauOne ({j} : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hCurrent : pin.pinnedNiveauOneCarry ∅ hEmpty j < 0)
    (hNextNonpositive : pin.pinnedNiveauOneCarry ∅ hEmpty (j + 1) ≤ 0)
    (hDifferenceAt :
      pin.pairedCarryDifference hEmpty (.niveauOne {j}) hSingleton j =
        -pin.pinnedNiveauOneCarry ∅ hEmpty j)
    (hSumAt : pin.pairedCarrySum hEmpty (.niveauOne {j}) hSingleton j = 0)
    (huNextPositive : 0 < sigma.u (j + 1)) :
    pin.pinnedNiveauOneCarry ∅ hEmpty (j + 1) = 0 ∧
      sigma.u (j + 1) = 1 ∧
      pin.pairedCarrySum hEmpty (.niveauOne {j}) hSingleton (j + 1) = 1 ∧
      pin.pairedCarryDifference hEmpty (.niveauOne {j}) hSingleton (j + 1) = 1 := by
  let xAt := pin.pinnedNiveauOneCarry ∅ hEmpty j
  let xNext := pin.pinnedNiveauOneCarry ∅ hEmpty (j + 1)
  let sNext := pin.pairedCarrySum hEmpty (.niveauOne {j}) hSingleton (j + 1)
  let dNext :=
    pin.pairedCarryDifference hEmpty (.niveauOne {j}) hSingleton (j + 1)
  change xAt < 0 at hCurrent
  change xNext ≤ 0 at hNextNonpositive
  have hBaseBound :=
    (pin.pinnedNiveauOneCarry_bound_or_exception hp3 ∅ hEmpty).resolve_right
      hNotExceptional
  have hProfileBound :=
    (pin.pinnedNiveauOneCarry_bound_or_exception hp3 {j} hSingleton).resolve_right
      hNotExceptional
  have hPairedBounds :=
    (pin.pairedCarry_bounds_or_exception hp3 hEmpty (.niveauOne {j}) hSingleton).resolve_right
      hNotExceptional
  have hxAtBound : |xAt| ≤ 2 := hBaseBound j
  have hxNextBound : |xNext| ≤ 2 := hBaseBound (j + 1)
  have hsNextBound : |sNext| ≤ 2 := hPairedBounds.1 (j + 1)
  have hdNextBound : |dNext| ≤ 2 := hPairedBounds.2 (j + 1)
  have hAlternative := pin.negativeBoundary_singleton_successor_alternative
    hEmpty j hSingleton hDifferenceAt hSumAt
  change (sigma.u (j + 1) : Int) = sNext ∨
    dNext = -(p : Int) * xAt at hAlternative
  have hSourceEq : (sigma.u (j + 1) : Int) = sNext := by
    rcases hAlternative with hSum | hDifference
    · exact hSum
    · rcases abs_le.mp hxAtBound with ⟨hxAtLower, hxAtUpper⟩
      rcases abs_le.mp hdNextBound with ⟨hdNextLower, hdNextUpper⟩
      interval_cases xAt <;> omega
  have hsNextPositive : 0 < sNext := by
    have huNextPositiveInt : (0 : Int) < sigma.u (j + 1) := by
      exact_mod_cast huNextPositive
    omega
  have hxNextZero : xNext = 0 := by
    by_contra hne
    have hxNextNegative : xNext < 0 := by omega
    have hSigns := pin.pairedCarry_sign_of_base_negative_of_not_exception hp3
      hNotExceptional hEmpty (.niveauOne {j}) hSingleton (j + 1) (by
        simpa only [baseCarryAt] using hxNextNegative)
    have : sNext ≤ 0 := by simpa only [sNext] using hSigns.1
    omega
  have hDoubleSum := pin.two_mul_pairedCarrySum hEmpty
    (.niveauOne {j}) hSingleton (j + 1)
  have hDoubleDifference := pin.two_mul_pairedCarryDifference hEmpty
    (.niveauOne {j}) hSingleton (j + 1)
  simp only [sameNiveauCarry, baseCarryAt] at hDoubleSum hDoubleDifference
  change 2 * sNext =
    pin.pinnedNiveauOneCarry {j} hSingleton (j + 1) + xNext at hDoubleSum
  have hCarryAtBound := abs_le.mp (hProfileBound (j + 1))
  have hsNextEq : sNext = 1 := by
    rcases abs_le.mp hsNextBound with ⟨hsNextLower, hsNextUpper⟩
    omega
  have hRelation : sNext - dNext = xNext := by
    dsimp only [sNext, dNext, xNext]
    omega
  have hdNextEq : dNext = 1 := by omega
  have huNextEq : sigma.u (j + 1) = 1 := by
    have hSourceEq' : (sigma.u (j + 1) : Int) = 1 := by omega
    exact_mod_cast hSourceEq'
  exact ⟨by simpa only [xNext] using hxNextZero, huNextEq,
    by simpa only [sNext] using hsNextEq,
    by simpa only [dNext] using hdNextEq⟩

/-- For a cycle of length at least three, the `j+2` alternatives contradict
the all-nonpositive carry hypothesis if the successor source coordinate is
positive. Hence the successor coordinate is zero in the positive-coordinate
branch of case (N.b). -/
theorem negativeBoundary_successor_zero_of_three_le
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hf3 : 3 ≤ f)
    (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma') (j : ZMod f)
    (hSingleton : Profile.niveauOne ({j} : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hAllNonpositive : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i ≤ 0)
    (hCurrent : pin.pinnedNiveauOneCarry ∅ hEmpty j < 0)
    (hDifferenceAt :
      pin.pairedCarryDifference hEmpty (.niveauOne {j}) hSingleton j =
        -pin.pinnedNiveauOneCarry ∅ hEmpty j)
    (hSumAt : pin.pairedCarrySum hEmpty (.niveauOne {j}) hSingleton j = 0) :
    sigma.u (j + 1) = 0 := by
  by_contra huNextNe
  have huNextPositive : 0 < sigma.u (j + 1) := Nat.pos_of_ne_zero huNextNe
  rcases pin.negativeBoundary_singleton_successor_positive hp3 hNotExceptional
      hEmpty j hSingleton hCurrent (hAllNonpositive (j + 1))
      hDifferenceAt hSumAt huNextPositive with
    ⟨_hxNextZero, _huNextEq, hsNextEq, hdNextEq⟩
  have hTwoNeZero : (2 : ZMod f) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    have hvalTwo : (2 : ZMod f).val = 2 :=
      ZMod.val_natCast_of_lt (by omega : 2 < f)
    rw [hvalTwo] at hval
    simp at hval
  have hIndexNe : j + 2 ≠ j := by
    intro h
    apply hTwoNeZero
    calc
      (2 : ZMod f) = (j + 2) - j := by ring
      _ = 0 := by rw [h]; simp
  have hNotMem : j + 2 ∉ ({j} : Set (ZMod f)) := by
    simpa only [Set.mem_singleton_iff] using hIndexNe
  have hBounds :=
    (pin.pairedCarry_bounds_or_exception hp3 hEmpty (.niveauOne {j}) hSingleton).resolve_right
      hNotExceptional
  have hsAtBound := abs_le.mp (hBounds.1 (j + 2))
  have hdAtBound := abs_le.mp (hBounds.2 (j + 2))
  rcases
      (pin.niveauOnePairedCarryAlternative_normalized hEmpty {j} hSingleton
        (j + 2)).2 hNotMem with hSum | hDifference
  · have hIndex : j + 2 - 1 = j + 1 := by ring
    rw [hIndex, hsNextEq] at hSum
    have huNonnegative : (0 : Int) ≤ sigma.u (j + 2) := by positivity
    omega
  · have hIndex : j + 2 - 1 = j + 1 := by ring
    rw [hIndex, hdNextEq] at hDifference
    omega

/-- In the exceptional two-cycle branch, a positive successor coordinate
forces the exact local configuration displayed in the manuscript: the base
carry is `-1`, the source coordinates are `p - 1, 1`, the target coordinates
are `p, p - 1`, and the empty profile is pinned to the singleton successor
profile. -/
theorem negativeBoundary_two_cycle_configuration
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hfEq : f = 2)
    (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma') (j : ZMod f)
    (hSingleton : Profile.niveauOne ({j} : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hPrev : pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) = 0)
    (hCurrent : pin.pinnedNiveauOneCarry ∅ hEmpty j < 0)
    (hAllNonpositive : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i ≤ 0)
    (huPositive : 0 < sigma.u j) (huNextPositive : 0 < sigma.u (j + 1)) :
    pin.pinnedNiveauOneCarry ∅ hEmpty j = -1 ∧
      sigma.u j = p - 1 ∧ sigma.u (j + 1) = 1 ∧
      sigma'.u j = p ∧ sigma'.u (j + 1) = p - 1 ∧
      pin.niveauOneTarget ∅ hEmpty = {j + 1} := by
  subst f
  have hIndex : j - 1 = j + 1 := by
    have hMinusOne : (-1 : ZMod 2) = 1 := by decide
    rw [sub_eq_add_neg, hMinusOne]
  rcases pin.negativeBoundary_singleton_local_consequences hp3 hNotExceptional
      hEmpty j hSingleton hPrev hCurrent huPositive with
    ⟨hDifferenceAt, hSumAt⟩
  rcases pin.negativeBoundary_singleton_successor_positive hp3 hNotExceptional
      hEmpty j hSingleton hCurrent (hAllNonpositive (j + 1))
      hDifferenceAt hSumAt huNextPositive with
    ⟨hxNextZero, huNextEq, hsNextEq, hdNextEq⟩
  have hAlternative :=
    pin.negativeBoundary_singleton_alternative hEmpty j hSingleton
  have huFormula :
      (sigma.u j : Int) =
        (p : Int) + pin.pinnedNiveauOneCarry ∅ hEmpty j := by
    rcases hAlternative with hSum | hDifference
    · rw [hIndex, hsNextEq, hSumAt] at hSum
      omega
    · rw [hIndex, hdNextEq, hDifferenceAt] at hDifference
      omega
  rcases pin.negativeBoundary_emptyCarry_coordinate hEmpty j hPrev hCurrent with
    ⟨hjNotTarget, huTargetAt, _huUpper⟩
  let xAt := pin.pinnedNiveauOneCarry ∅ hEmpty j
  change xAt < 0 at hCurrent
  change (sigma.u j : Int) = (p : Int) + xAt at huFormula
  have hxBound :=
    (pin.pinnedNiveauOneCarry_bound_or_exception hp3 ∅ hEmpty).resolve_right
      hNotExceptional
  have hxAtBound : |xAt| ≤ 2 := hxBound j
  have hTargetNextAbs := pin.emptyCarry_targetCoordinate_eq_abs hEmpty j
  change (sigma'.u (j + 1) : Int) =
    |(sigma.u (j + 1) : Int) + (p : Int) * xAt -
      pin.pinnedNiveauOneCarry ∅ hEmpty (j + 1)| at hTargetNextAbs
  rw [huNextEq, hxNextZero, sub_zero] at hTargetNextAbs
  have huTargetNextLe := sigma'.u_le (j + 1)
  have huTargetNextLeInt : (sigma'.u (j + 1) : Int) ≤ (p : Int) := by
    exact_mod_cast huTargetNextLe
  have hxCases : xAt = -2 ∨ xAt = -1 := by
    rcases abs_le.mp hxAtBound with ⟨hxLower, hxUpper⟩
    omega
  have hxAtEq : xAt = -1 := by
    rcases hxCases with hxAtEq | hxAtEq
    · rw [hxAtEq] at hTargetNextAbs
      norm_num only [mul_neg, mul_one] at hTargetNextAbs
      rw [abs_of_nonpos (by omega)] at hTargetNextAbs
      omega
    · exact hxAtEq
  have huAtEq : sigma.u j = p - 1 := by
    have huAtEqInt : (sigma.u j : Int) = (p : Int) - 1 := by
      rw [hxAtEq] at huFormula
      omega
    omega
  have huTargetAtEq : sigma'.u j = p := by
    change (sigma'.u j : Int) = (sigma.u j : Int) - xAt at huTargetAt
    have huTargetAtEqInt : (sigma'.u j : Int) = (p : Int) := by
      rw [huAtEq, hxAtEq] at huTargetAt
      norm_num at huTargetAt ⊢
      omega
    exact_mod_cast huTargetAtEqInt
  have huTargetNextEq : sigma'.u (j + 1) = p - 1 := by
    have huTargetNextEqInt :
        (sigma'.u (j + 1) : Int) = (p : Int) - 1 := by
      rw [hxAtEq] at hTargetNextAbs
      norm_num only [mul_neg, mul_one] at hTargetNextAbs
      rw [abs_of_nonpos (by omega)] at hTargetNextAbs
      omega
    omega
  have hjNextTarget : j + 1 ∈ pin.niveauOneTarget ∅ hEmpty := by
    by_contra hjNextNotTarget
    have hEquation := pin.pinnedNiveauOneCarry_spec ∅ hEmpty (j + 1)
    simp [niveauOneCarryInput, Profile.sign, Profile.indicator,
      Profile.Contains, Profile.set, hjNextNotTarget] at hEquation
    change (sigma'.u (j + 1) : Int) - (sigma.u (j + 1) : Int) =
      (p : Int) * xAt -
        pin.pinnedNiveauOneCarry ∅ hEmpty (j + 1) at hEquation
    rw [huNextEq, huTargetNextEq, hxAtEq, hxNextZero] at hEquation
    norm_num at hEquation
    omega
  have hIndexCases (i : ZMod 2) : i = j ∨ i = j + 1 := by
    have hValLt : (i - j).val < 2 := ZMod.val_lt (i - j)
    have hCast : (((i - j).val : Nat) : ZMod 2) = i - j :=
      ZMod.natCast_zmod_val (i - j)
    have hResidue : i - j = 0 ∨ i - j = 1 := by
      interval_cases hVal : (i - j).val
      · left
        simpa using hCast.symm
      · right
        simpa using hCast.symm
    rcases hResidue with hZero | hOne
    · left
      calc
        i = (i - j) + j := by ring
        _ = j := by rw [hZero]; simp
    · right
      calc
        i = (i - j) + j := by ring
        _ = j + 1 := by rw [hOne]; ring
  have hTargetEq : pin.niveauOneTarget ∅ hEmpty = {j + 1} := by
    ext i
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hi
      rcases hIndexCases i with hiEq | hiEq
      · subst i
        exact (hjNotTarget hi).elim
      · exact hiEq
    · intro hi
      rw [hi]
      exact hjNextTarget
  exact ⟨by simpa only [xAt] using hxAtEq, huAtEq, huNextEq,
    huTargetAtEq, huTargetNextEq, hTargetEq⟩

/-- For the exact two-cycle coordinate configuration, rotating the manuscript's
niveau-two profile `{0, 3}` to the chosen boundary index produces a profile
that cannot be compatible with the target.  The contradiction follows
directly from its two adjacent carry equations and half-period symmetry. -/
theorem negativeBoundary_two_cycle_witness_incompatible
    {p : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ 2} {chars : FundamentalCharacterSystem p 2 I A}
    {sigma sigma' : PhantomWeight p 2} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (j : ZMod 2)
    (huAt : sigma.u j = p - 1) (huNext : sigma.u (j + 1) = 1)
    (huTargetAt : sigma'.u j = p)
    (huTargetNext : sigma'.u (j + 1) = p - 1) :
    ∃ (J : Set (ZMod 4))
        (hComplementary : ∀ i, i ∈ J ↔ i + 2 ∉ J),
      Profile.niveauTwo J hComplementary ∉
        compatibleProfiles hp hf chars sigma sigma' := by
  fin_cases j
  · let J : Set (ZMod 4) := {0, 3}
    have hComplementary : ∀ i, i ∈ J ↔ i + 2 ∉ J := by
      dsimp only [J]
      decide
    refine ⟨J, hComplementary, ?_⟩
    intro hJ
    let x := pin.pinnedNiveauTwoCarry J hComplementary hJ
    let K := pin.niveauTwoTarget J hComplementary hJ
    let hK := pin.niveauTwoTarget_complementary J hComplementary hJ
    let e0 := (Profile.niveauTwo (f := 2) K hK).sign (0 : ZMod 4)
    let e1 := (Profile.niveauTwo (f := 2) K hK).sign (1 : ZMod 4)
    let x0 := x (0 : ZMod 4)
    let x1 := x (1 : ZMod 4)
    have he0 : e0 = -1 ∨ e0 = 1 := by
      classical
      by_cases hMem : (0 : ZMod 4) ∈ K
      · left
        simp [e0, Profile.sign, Profile.indicator, Profile.Contains,
          Profile.set, hMem]
      · right
        simp [e0, Profile.sign, Profile.indicator, Profile.Contains,
          Profile.set, hMem]
    have he1 : e1 = -1 ∨ e1 = 1 := by
      classical
      by_cases hMem : (1 : ZMod 4) ∈ K
      · left
        simp [e1, Profile.sign, Profile.indicator, Profile.Contains,
          Profile.set, hMem]
      · right
        simp [e1, Profile.sign, Profile.indicator, Profile.Contains,
          Profile.set, hMem]
    have hBound := pin.pinnedNiveauTwoCarry_abs_le_two hp3 J hComplementary hJ
    have hx0Bound : |x0| ≤ 2 := hBound 0
    have hx1Bound : |x1| ≤ 2 := hBound 1
    have hSpec := pin.pinnedNiveauTwoCarry_spec J hComplementary hJ
    have hAnti := niveauTwoCarryEquation_antiPeriodic hp hf sigma sigma' J K
      hComplementary hK hSpec
    have hAntiOne := hAnti (1 : ZMod 4)
    have hEquationZero := hSpec (0 : ZMod 4)
    have hEquationOne := hSpec (1 : ZMod 4)
    have hSourceZero : sigma.periodicU hf (0 : ZMod 4) = p - 1 := by
      simpa [PhantomWeight.periodicU, periodicIndex] using huAt
    have hSourceOne : sigma.periodicU hf (1 : ZMod 4) = 1 := by
      simpa [PhantomWeight.periodicU, periodicIndex] using huNext
    have hTargetZero : sigma'.periodicU hf (0 : ZMod 4) = p := by
      simpa [PhantomWeight.periodicU, periodicIndex] using huTargetAt
    have hTargetOne : sigma'.periodicU hf (1 : ZMod 4) = p - 1 := by
      simpa [PhantomWeight.periodicU, periodicIndex] using huTargetNext
    have hSourceSignZero :
        (Profile.niveauTwo (f := 2) J hComplementary).sign
          (0 : ZMod 4) = -1 := by
      classical
      simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, J]
    have hSourceSignOne :
        (Profile.niveauTwo (f := 2) J hComplementary).sign
          (1 : ZMod 4) = 1 := by
      have hNotMem : (1 : ZMod 4) ∉ J := by decide
      classical
      simp [Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hNotMem]
    change x (1 + 2) = -x 1 at hAntiOne
    norm_num at hAntiOne
    have hPrevious : x (-1 : ZMod 4) = -x 1 := by
      rw [show (-1 : ZMod 4) = 3 by decide]
      exact hAntiOne
    change e0 * (sigma'.periodicU hf 0 : Int) -
        (Profile.niveauTwo (f := 2) J hComplementary).sign
          (0 : ZMod 4) *
          (sigma.periodicU hf 0 : Int) =
      (p : Int) * x (0 - 1) - x 0 at hEquationZero
    change e1 * (sigma'.periodicU hf 1 : Int) -
        (Profile.niveauTwo (f := 2) J hComplementary).sign
          (1 : ZMod 4) *
          (sigma.periodicU hf 1 : Int) =
      (p : Int) * x (1 - 1) - x 1 at hEquationOne
    norm_num at hEquationZero hEquationOne
    rw [hSourceZero, hTargetZero, hSourceSignZero, hPrevious] at hEquationZero
    rw [hSourceOne, hTargetOne, hSourceSignOne] at hEquationOne
    have hCastSub : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
    have hEquationZero' :
        e0 * (p : Int) + ((p : Int) - 1) =
          -(p : Int) * x1 - x0 := by
      dsimp only [x0, x1]
      rw [hCastSub] at hEquationZero
      linear_combination hEquationZero
    have hEquationOne' :
        e1 * ((p : Int) - 1) - 1 =
          (p : Int) * x0 - x1 := by
      dsimp only [x0, x1]
      rw [hCastSub] at hEquationOne
      linear_combination hEquationOne
    rcases abs_le.mp hx0Bound with ⟨hx0Lower, hx0Upper⟩
    rcases abs_le.mp hx1Bound with ⟨hx1Lower, hx1Upper⟩
    rcases he0 with he0 | he0 <;> rcases he1 with he1 | he1 <;>
      simp only [he0, he1] at hEquationZero' hEquationOne' <;>
      interval_cases x0 <;> interval_cases x1 <;> omega
  · let J : Set (ZMod 4) := {0, 1}
    have hComplementary : ∀ i, i ∈ J ↔ i + 2 ∉ J := by
      dsimp only [J]
      decide
    refine ⟨J, hComplementary, ?_⟩
    intro hJ
    let x := pin.pinnedNiveauTwoCarry J hComplementary hJ
    let K := pin.niveauTwoTarget J hComplementary hJ
    let hK := pin.niveauTwoTarget_complementary J hComplementary hJ
    let e1 := (Profile.niveauTwo (f := 2) K hK).sign (1 : ZMod 4)
    let e2 := (Profile.niveauTwo (f := 2) K hK).sign (2 : ZMod 4)
    let x1 := x (1 : ZMod 4)
    let x2 := x (2 : ZMod 4)
    have he1 : e1 = -1 ∨ e1 = 1 := by
      classical
      by_cases hMem : (1 : ZMod 4) ∈ K
      · left
        simp [e1, Profile.sign, Profile.indicator, Profile.Contains,
          Profile.set, hMem]
      · right
        simp [e1, Profile.sign, Profile.indicator, Profile.Contains,
          Profile.set, hMem]
    have he2 : e2 = -1 ∨ e2 = 1 := by
      classical
      by_cases hMem : (2 : ZMod 4) ∈ K
      · left
        simp [e2, Profile.sign, Profile.indicator, Profile.Contains,
          Profile.set, hMem]
      · right
        simp [e2, Profile.sign, Profile.indicator, Profile.Contains,
          Profile.set, hMem]
    have hBound := pin.pinnedNiveauTwoCarry_abs_le_two hp3 J hComplementary hJ
    have hx1Bound : |x1| ≤ 2 := hBound 1
    have hx2Bound : |x2| ≤ 2 := hBound 2
    have hSpec := pin.pinnedNiveauTwoCarry_spec J hComplementary hJ
    have hAnti := niveauTwoCarryEquation_antiPeriodic hp hf sigma sigma' J K
      hComplementary hK hSpec
    have hAntiZero := hAnti (0 : ZMod 4)
    have hEquationOne := hSpec (1 : ZMod 4)
    have hEquationTwo := hSpec (2 : ZMod 4)
    have hSourceOne : sigma.periodicU hf (1 : ZMod 4) = p - 1 := by
      simpa [PhantomWeight.periodicU, periodicIndex] using huAt
    have hSourceTwo : sigma.periodicU hf (2 : ZMod 4) = 1 := by
      simpa [PhantomWeight.periodicU, periodicIndex] using huNext
    have hTargetOne : sigma'.periodicU hf (1 : ZMod 4) = p := by
      simpa [PhantomWeight.periodicU, periodicIndex] using huTargetAt
    have hTargetTwo : sigma'.periodicU hf (2 : ZMod 4) = p - 1 := by
      simpa [PhantomWeight.periodicU, periodicIndex] using huTargetNext
    have hSourceSignOne :
        (Profile.niveauTwo (f := 2) J hComplementary).sign
          (1 : ZMod 4) = -1 := by
      classical
      simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, J]
    have hSourceSignTwo :
        (Profile.niveauTwo (f := 2) J hComplementary).sign
          (2 : ZMod 4) = 1 := by
      have hNotMem : (2 : ZMod 4) ∉ J := by decide
      classical
      simp [Profile.sign, Profile.indicator, Profile.Contains,
        Profile.set, hNotMem]
    change x (0 + 2) = -x 0 at hAntiZero
    norm_num at hAntiZero
    have hPrevious : x 0 = -x 2 := by omega
    change e1 * (sigma'.periodicU hf 1 : Int) -
        (Profile.niveauTwo (f := 2) J hComplementary).sign
          (1 : ZMod 4) *
          (sigma.periodicU hf 1 : Int) =
      (p : Int) * x (1 - 1) - x 1 at hEquationOne
    change e2 * (sigma'.periodicU hf 2 : Int) -
        (Profile.niveauTwo (f := 2) J hComplementary).sign
          (2 : ZMod 4) *
          (sigma.periodicU hf 2 : Int) =
      (p : Int) * x (2 - 1) - x 2 at hEquationTwo
    norm_num at hEquationOne hEquationTwo
    rw [hSourceOne, hTargetOne, hSourceSignOne, hPrevious] at hEquationOne
    rw [hSourceTwo, hTargetTwo, hSourceSignTwo] at hEquationTwo
    have hCastSub : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
    have hEquationOne' :
        e1 * (p : Int) + ((p : Int) - 1) =
          -(p : Int) * x2 - x1 := by
      dsimp only [x1, x2]
      rw [hCastSub] at hEquationOne
      linear_combination hEquationOne
    have hEquationTwo' :
        e2 * ((p : Int) - 1) - 1 =
          (p : Int) * x1 - x2 := by
      dsimp only [x1, x2]
      rw [hCastSub] at hEquationTwo
      linear_combination hEquationTwo
    rcases abs_le.mp hx1Bound with ⟨hx1Lower, hx1Upper⟩
    rcases abs_le.mp hx2Bound with ⟨hx2Lower, hx2Upper⟩
    rcases he1 with he1 | he1 <;> rcases he2 with he2 | he2 <;>
      simp only [he1, he2] at hEquationOne' hEquationTwo' <;>
      interval_cases x1 <;> interval_cases x2 <;> omega

/-- In the positive-coordinate branch of case (N.b), the successor source
coordinate is zero for every cycle length.  Length at least three is handled
by the local alternatives at `j+2`; length two is excluded by the explicit
niveau-two witness above. -/
theorem negativeBoundary_successor_zero
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma') (j : ZMod f)
    (hSingleton : Profile.niveauOne ({j} : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hPrev : pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) = 0)
    (hAllNonpositive : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i ≤ 0)
    (hCurrent : pin.pinnedNiveauOneCarry ∅ hEmpty j < 0)
    (huPositive : 0 < sigma.u j) :
    sigma.u (j + 1) = 0 := by
  rcases pin.negativeBoundary_singleton_local_consequences hp3 hNotExceptional
      hEmpty j hSingleton hPrev hCurrent huPositive with
    ⟨hDifferenceAt, hSumAt⟩
  by_cases hfEq : f = 2
  · by_contra huNextNe
    have huNextPositive : 0 < sigma.u (j + 1) := Nat.pos_of_ne_zero huNextNe
    rcases pin.negativeBoundary_two_cycle_configuration hp3 hfEq hNotExceptional
        hEmpty j hSingleton hPrev hCurrent hAllNonpositive huPositive
        huNextPositive with
      ⟨_hxAt, huAt, huNext, huTargetAt, huTargetNext, _hTarget⟩
    have hTargetNoncritical :
        sigma' ≠ PhantomWeight.critical p f sigma'.t := by
      intro hCritical
      have hCoordinate := congrArg (fun tau : PhantomWeight p f => tau.u j)
        hCritical
      simp only [PhantomWeight.critical, PhantomWeight.constantWeight] at hCoordinate
      omega
    subst f
    rcases pin.negativeBoundary_two_cycle_witness_incompatible hp3 j huAt
        huNext huTargetAt huTargetNext with ⟨J, hComplementary, hIncompatible⟩
    have hSource : profileCharacterPair hp hf chars sigma
          (.niveauTwo J hComplementary) ∈
        semisimpleCharacterSet hp hf chars sigma :=
      ⟨.niveauTwo J hComplementary, rfl⟩
    rcases hsubset hSource with ⟨K, hPair⟩
    have hCompatible : Profile.niveauTwo J hComplementary ∈
        compatibleProfiles hp hf chars sigma sigma' := by
      cases K with
      | niveauOne K =>
          have hScalars := crossNiveauProfileCharacterPair_eq_implies_scalar
            hp hf chars sigma' sigma K J hComplementary hPair
          rcases noncritical_niveauTwoProfileCharacterPair_eq_niveauOne hp3 hf
              chars sigma' K hScalars.1 hTargetNoncritical with
            ⟨L, hL, hConvert⟩
          rw [mem_compatibleProfiles_iff]
          refine ⟨.niveauTwo L hL, rfl, ?_⟩
          exact hPair.symm.trans hConvert.symm
      | niveauTwo K hK =>
          rw [mem_compatibleProfiles_iff]
          exact ⟨.niveauTwo K hK, rfl, hPair.symm⟩
    exact hIncompatible hCompatible
  · have hf3 : 3 ≤ f := by omega
    exact pin.negativeBoundary_successor_zero_of_three_le hp3 hf3
      hNotExceptional hEmpty j hSingleton hAllNonpositive hCurrent
      hDifferenceAt hSumAt

/-- If a negative boundary starts at a zero source coordinate but its negative
string does not reach a positive source coordinate, the successor source
coordinate is zero.  This is the immediate `u_j = 0` branch of case (N.b). -/
theorem negativeBoundary_current_zero_successor_zero
    {f : Nat} {x : ZMod f → Int} {u : ZMod f → Nat} (j : ZMod f)
    (hCurrent : x j < 0) (huZero : u j = 0)
    (hNoPositive : ¬ NegativeStringToPositive x u j) :
    u (j + 1) = 0 := by
  by_contra huNextNe
  apply hNoPositive
  refine ⟨0, ?_, ?_⟩
  · intro k hk
    have hkZero : k = 0 := by omega
    subst k
    simpa using And.intro hCurrent huZero
  · simpa using Nat.pos_of_ne_zero huNextNe

/-- The source coordinate following a case-(N.b) boundary is zero: the
current-zero branch is definitional, while the positive branch is the carry
argument above. -/
-- KLSposet.Pinning.negativeBoundary_noPositive_successor_zero formalizes \label{thm:preliminaries} in poset.tex.
theorem negativeBoundary_noPositive_successor_zero
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma') (j : ZMod f)
    (hSingleton : Profile.niveauOne ({j} : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hPrev : pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) = 0)
    (hAllNonpositive : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i ≤ 0)
    (hCurrent : pin.pinnedNiveauOneCarry ∅ hEmpty j < 0)
    (hNoPositive : ¬ NegativeStringToPositive
      (pin.pinnedNiveauOneCarry ∅ hEmpty) sigma.u j) :
    sigma.u (j + 1) = 0 := by
  by_cases huZero : sigma.u j = 0
  · exact negativeBoundary_current_zero_successor_zero j hCurrent huZero
      hNoPositive
  · have hNotExceptional : ¬ ExceptionalCarryPair sigma sigma' := by
      intro hExceptional
      rcases hExceptional with ⟨rfl, hu, hu', ht⟩
      exact (exceptionalSemisimpleCharacterSets_incomparable hf chars sigma
        sigma' hu hu' ht).1 hsubset
    exact pin.negativeBoundary_successor_zero hp3 hNotExceptional hEmpty j
      hSingleton hsubset hPrev hAllNonpositive hCurrent
      (Nat.pos_of_ne_zero huZero)

/-- When every source coordinate and every empty-profile carry is strictly
positive and negative respectively, the singleton-profile calculation in
`lem:x-negative-u-positive` determines each source coordinate from the
empty carry at the same index. -/
theorem negativeCarry_all_source_positive_coordinate_formula
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hNegative : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i < 0)
    (hPositive : ∀ i, 0 < sigma.u i) :
    ∀ i, (sigma.u i : Int) = (p : Int) + 1 +
      pin.pinnedNiveauOneCarry ∅ hEmpty i := by
  classical
  intro i
  let J : Set (ZMod f) := {i + 1}
  have hJ : Profile.niveauOne J ∈
      compatibleProfiles hp hf chars sigma sigma' :=
    niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
      hsubset J
  have hPrevNot : (i + 1) - 1 ∉ J := by
    simp only [J, Set.mem_singleton_iff, add_sub_cancel_right]
    intro h
    have hone : (1 : ZMod f) = 0 := by
      have hSub := congrArg (fun z : ZMod f ↦ z - i) h
      simpa using hSub.symm
    rw [ZMod.one_eq_zero_iff] at hone
    omega
  have hMem : i + 1 ∈ J := by simp only [J, Set.mem_singleton_iff]
  have hNextNot : (i + 1) + 1 ∉ J := by
    simp only [J, Set.mem_singleton_iff]
    intro h
    have hone : (1 : ZMod f) = 0 := by
      have hSub := congrArg (fun z : ZMod f ↦ z - (i + 1)) h
      simpa using hSub
    rw [ZMod.one_eq_zero_iff] at hone
    omega
  have hLocal := pin.niveauOne_negativeCarries_positiveCoordinates_local_consequences
    hp3 hEmpty J hJ (i + 1) hPrevNot hMem hNextNot
    (hNegative ((i + 1) - 1)) (hNegative (i + 1))
    (hNegative ((i + 1) + 1)) (hPositive ((i + 1) - 1))
    (hPositive (i + 1)) (hPositive ((i + 1) + 1))
  simpa only [add_sub_cancel_right] using hLocal.1

/-- In the all-positive-source subcase of case `(-)`, every empty carry is
one of the two values `-1` and `-2`, exactly as in the manuscript. -/
theorem negativeCarry_all_source_positive_carry_cases
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hNegative : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i < 0)
    (hPositive : ∀ i, 0 < sigma.u i) :
    ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i = -1 ∨
      pin.pinnedNiveauOneCarry ∅ hEmpty i = -2 := by
  have hFormula := pin.negativeCarry_all_source_positive_coordinate_formula
    hp3 hsubset hEmpty hNegative hPositive
  have hBound : ∀ i, |pin.pinnedNiveauOneCarry ∅ hEmpty i| ≤ 2 := by
    rcases pin.pinnedNiveauOneCarry_bound_or_exception hp3 ∅ hEmpty with
      hBound | hExceptional
    · exact hBound
    · rcases hExceptional with ⟨rfl, hu, hu', ht⟩
      exact False.elim
        ((exceptionalSemisimpleCharacterSets_incomparable hf chars
          sigma sigma' hu hu' ht).1 hsubset)
  intro i
  have hiBound := abs_le.mp (hBound i)
  have hiNegative := hNegative i
  have huLe : (sigma.u i : Int) ≤ (p : Int) := by
    exact_mod_cast sigma.u_le i
  have hiFormula := hFormula i
  omega

/-- The constant `-1` carry subcase of the all-positive-source branch is the
Steinberg-to-Barsotti--Tate pair with unchanged determinant parameter. -/
theorem negativeCarry_all_source_positive_neg_one_classification
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hNegative : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i < 0)
    (hPositive : ∀ i, 0 < sigma.u i)
    (hAllNegOne : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i = -1) :
    sigma = PhantomWeight.steinberg p f sigma.t ∧
      sigma' = PhantomWeight.barsottiTate p f (by omega) sigma.t := by
  classical
  have hFormula := pin.negativeCarry_all_source_positive_coordinate_formula
    hp3 hsubset hEmpty hNegative hPositive
  have hSourceCoordinates : ∀ i, sigma.u i = p := by
    intro i
    have hi := hFormula i
    rw [hAllNegOne i] at hi
    omega
  have hCarry := pin.pinnedNiveauOneCarry_spec ∅ hEmpty
  have hTargetNotMem : ∀ i, i ∉ pin.niveauOneTarget ∅ hEmpty := by
    intro i hi
    have hEquation := hCarry i
    rw [hAllNegOne (i - 1), hAllNegOne i] at hEquation
    simp [niveauOneCarryInput, Profile.sign, Profile.indicator,
      Profile.Contains, Profile.set, hi, hSourceCoordinates i] at hEquation
    omega
  have hTargetCoordinates : ∀ i, sigma'.u i = 1 := by
    intro i
    have hEquation := hCarry i
    rw [hAllNegOne (i - 1), hAllNegOne i] at hEquation
    simp [niveauOneCarryInput, Profile.sign, Profile.indicator,
      Profile.Contains, Profile.set, hTargetNotMem i, hSourceCoordinates i]
      at hEquation
    omega
  have hTargetEmpty : pin.niveauOneTarget ∅ hEmpty = ∅ := by
    ext i
    simp [hTargetNotMem i]
  have hPair :
      profileCharacterPair hp hf chars sigma (.niveauOne ∅) =
        profileCharacterPair hp hf chars sigma' (.niveauOne ∅) := by
    have hPair' := pin.target_pair_eq (.niveauOne (∅ : Set (ZMod f))) hEmpty
    rw [pin.niveauOneTarget_spec ∅ hEmpty, hTargetEmpty] at hPair'
    exact hPair'
  have hCongruence := niveauOneProfileSum_congr_left_of_pair_eq hp hf chars
    sigma sigma' ∅ ∅ hPair
  have htDifference : sigma'.t - sigma.t = 0 := by
    simpa [niveauOneProfileSum] using hCongruence.symm
  have ht : sigma'.t = sigma.t := sub_eq_zero.mp htDifference
  constructor
  · apply PhantomWeight.ext
    · funext i
      simp [PhantomWeight.steinberg, PhantomWeight.constantWeight,
        hSourceCoordinates i]
    · rfl
  · apply PhantomWeight.ext
    · funext i
      simp [PhantomWeight.barsottiTate, PhantomWeight.constantWeight,
        hTargetCoordinates i]
    · exact ht

/-- The constant `-2` carry subcase forces both weights to be the same
critical weight; it is therefore impossible in the manuscript's proper
containment setting. -/
theorem negativeCarry_all_source_positive_neg_two_classification
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hNegative : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i < 0)
    (hPositive : ∀ i, 0 < sigma.u i)
    (hAllNegTwo : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i = -2) :
    sigma = PhantomWeight.critical p f sigma.t ∧
      sigma' = PhantomWeight.critical p f sigma.t := by
  classical
  have hFormula := pin.negativeCarry_all_source_positive_coordinate_formula
    hp3 hsubset hEmpty hNegative hPositive
  have hSourceCoordinates : ∀ i, sigma.u i = p - 1 := by
    intro i
    have hi := hFormula i
    rw [hAllNegTwo i] at hi
    omega
  have hCarry := pin.pinnedNiveauOneCarry_spec ∅ hEmpty
  have hTargetMem : ∀ i, i ∈ pin.niveauOneTarget ∅ hEmpty := by
    intro i
    by_contra hi
    have hEquation := hCarry i
    rw [hAllNegTwo (i - 1), hAllNegTwo i] at hEquation
    simp [niveauOneCarryInput, Profile.sign, Profile.indicator,
      Profile.Contains, Profile.set, hi, hSourceCoordinates i] at hEquation
    have huTarget := sigma'.u_le i
    omega
  have hTargetCoordinates : ∀ i, sigma'.u i = p - 1 := by
    intro i
    have hEquation := hCarry i
    rw [hAllNegTwo (i - 1), hAllNegTwo i] at hEquation
    simp [niveauOneCarryInput, Profile.sign, Profile.indicator,
      Profile.Contains, Profile.set, hTargetMem i, hSourceCoordinates i]
      at hEquation
    omega
  have hTargetFull : pin.niveauOneTarget ∅ hEmpty = Set.univ := by
    ext i
    simp [hTargetMem i]
  have hSource : sigma = PhantomWeight.critical p f sigma.t := by
    apply PhantomWeight.ext
    · funext i
      simp [PhantomWeight.critical, PhantomWeight.constantWeight,
        hSourceCoordinates i]
    · rfl
  have hTarget : sigma' = PhantomWeight.critical p f sigma'.t := by
    apply PhantomWeight.ext
    · funext i
      simp [PhantomWeight.critical, PhantomWeight.constantWeight,
        hTargetCoordinates i]
    · rfl
  have hPair :
      profileCharacterPair hp hf chars sigma (.niveauOne ∅) =
        profileCharacterPair hp hf chars sigma' (.niveauOne Set.univ) := by
    have hPair' := pin.target_pair_eq (.niveauOne (∅ : Set (ZMod f))) hEmpty
    rw [pin.niveauOneTarget_spec ∅ hEmpty, hTargetFull] at hPair'
    exact hPair'
  have hCongruence := niveauOneProfileSum_congr_left_of_pair_eq hp hf chars
    sigma sigma' ∅ Set.univ hPair
  have hTargetSum := critical_niveauOneProfileSum_univ_eq_zero hp3 hf sigma'.t
  rw [hTarget] at hCongruence
  rw [hTargetSum] at hCongruence
  have htDifference : sigma'.t - sigma.t = 0 := by
    simpa [niveauOneProfileSum] using hCongruence.symm
  have ht : sigma'.t = sigma.t := sub_eq_zero.mp htDifference
  exact ⟨hSource, hTarget.trans (by rw [ht])⟩

/-- If both carry values occur in the all-positive-source subcase, there is a
cyclic transition from `-2` to `-1`. -/
theorem negativeCarry_all_source_positive_mixed_transition
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hNegative : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i < 0)
    (hPositive : ∀ i, 0 < sigma.u i)
    (hNotAllNegOne : ¬ ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i = -1)
    (hNotAllNegTwo : ¬ ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i = -2) :
    ∃ j, pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) = -2 ∧
      pin.pinnedNiveauOneCarry ∅ hEmpty j = -1 := by
  have hCases := pin.negativeCarry_all_source_positive_carry_cases hp3
    hsubset hEmpty hNegative hPositive
  push_neg at hNotAllNegOne hNotAllNegTwo
  rcases hNotAllNegOne with ⟨i, hiNotNegOne⟩
  rcases hNotAllNegTwo with ⟨k, hkNotNegTwo⟩
  have hiNegTwo : pin.pinnedNiveauOneCarry ∅ hEmpty i = -2 :=
    (hCases i).resolve_left hiNotNegOne
  have hkNegOne : pin.pinnedNiveauOneCarry ∅ hEmpty k = -1 :=
    (hCases k).resolve_right hkNotNegTwo
  have hBoundary := exists_cyclic_predicate_boundary (by omega)
    (fun r : ZMod f ↦ pin.pinnedNiveauOneCarry ∅ hEmpty r = -1)
    ⟨k, hkNegOne⟩ (by
      intro hAll
      rw [hAll i] at hiNegTwo
      omega)
  rcases hBoundary with ⟨j, hPrevNot, hj⟩
  exact ⟨j, (hCases (j - 1)).resolve_left hPrevNot, hj⟩

/-- The manuscript's mixed `(-2,-1)` transition in the all-positive-source
branch can occur only for a two-cycle. -/
theorem negativeCarry_all_source_positive_transition_forces_two
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hNegative : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i < 0)
    (hPositive : ∀ i, 0 < sigma.u i) (j : ZMod f)
    (hPrev : pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) = -2)
    (hCurrent : pin.pinnedNiveauOneCarry ∅ hEmpty j = -1) :
    f = 2 := by
  classical
  let J : Set (ZMod f) := {j - 1}
  have hJ : Profile.niveauOne J ∈
      compatibleProfiles hp hf chars sigma sigma' :=
    niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
      hsubset J
  have hOneNeZero : (1 : ZMod f) ≠ 0 := by
    rw [Ne, ZMod.one_eq_zero_iff]
    omega
  have hPrevNot : (j - 1) - 1 ∉ J := by
    simp only [J, Set.mem_singleton_iff]
    intro h
    apply hOneNeZero
    calc
      (1 : ZMod f) = (j - 1) - ((j - 1) - 1) := by ring
      _ = 0 := by rw [h]; simp
  have hMem : j - 1 ∈ J := by simp only [J, Set.mem_singleton_iff]
  have hNextNot : (j - 1) + 1 ∉ J := by
    simp only [J, Set.mem_singleton_iff]
    intro h
    apply hOneNeZero
    calc
      (1 : ZMod f) = ((j - 1) + 1) - (j - 1) := by ring
      _ = 0 := by rw [h]; simp
  have hLocal := pin.niveauOne_negativeCarries_positiveCoordinates_local_consequences
    hp3 hEmpty J hJ (j - 1) hPrevNot hMem hNextNot
    (hNegative ((j - 1) - 1)) (hNegative (j - 1))
    (hNegative ((j - 1) + 1)) (hPositive ((j - 1) - 1))
    (hPositive (j - 1)) (hPositive ((j - 1) + 1))
  have hSourceFormula := pin.negativeCarry_all_source_positive_coordinate_formula
    hp3 hsubset hEmpty hNegative hPositive
  have huPrev : (sigma.u (j - 1) : Int) = (p : Int) - 1 := by
    have h := hSourceFormula (j - 1)
    rw [hPrev] at h
    omega
  have hdPrev :
      pin.pairedCarryDifference hEmpty (.niveauOne J) hJ (j - 1) = 1 := by
    omega
  have hNotExceptional : ¬ ExceptionalCarryPair sigma sigma' := by
    intro hExceptional
    rcases hExceptional with ⟨rfl, hu, hu', ht⟩
    exact (exceptionalSemisimpleCharacterSets_incomparable hf chars
      sigma sigma' hu hu' ht).1 hsubset
  have hBounds :=
    (pin.pairedCarry_bounds_or_exception hp3 hEmpty (.niveauOne J) hJ).resolve_right
      hNotExceptional
  have hsDouble := pin.two_mul_pairedCarrySum hEmpty (.niveauOne J) hJ (j - 1)
  have hdDouble := pin.two_mul_pairedCarryDifference hEmpty (.niveauOne J) hJ (j - 1)
  have hsPrev : pin.pairedCarrySum hEmpty (.niveauOne J) hJ (j - 1) = -1 := by
    simp only [baseCarryAt, hPrev] at hsDouble hdDouble
    omega
  have hjNot : j ∉ J := by
    simp only [J, Set.mem_singleton_iff]
    intro h
    apply hOneNeZero
    calc
      (1 : ZMod f) = j - (j - 1) := by ring
      _ = 0 := by rw [← h]; simp
  have huCurrent : (sigma.u j : Int) = p := by
    have h := hSourceFormula j
    rw [hCurrent] at h
    omega
  have hsCurrent : pin.pairedCarrySum hEmpty (.niveauOne J) hJ j = 0 := by
    rcases (pin.niveauOnePairedCarryAlternative_normalized hEmpty J hJ j).2
        hjNot with hSum | hDifference
    · rw [hsPrev] at hSum
      omega
    · rw [hdPrev] at hDifference
      have hdBound := abs_le.mp (hBounds.2 j)
      omega
  have hNextMem : j + 1 ∈ J :=
    pin.niveauOne_negativeCarries_positiveCoordinate_sumPrevZero_mem hp3
      hEmpty J hJ (j + 1) (by simpa only [add_sub_cancel_right] using hNegative j)
      (hNegative (j + 1)) (hPositive (j + 1))
      (by simpa only [add_sub_cancel_right] using hsCurrent)
  have hIndex : j + 1 = j - 1 := by
    simpa only [J, Set.mem_singleton_iff] using hNextMem
  by_contra hfNe
  have hfGt : 2 < f := by omega
  have hTwoNeZero : (2 : ZMod f) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    have hvalTwo : (2 : ZMod f).val = 2 :=
      ZMod.val_natCast_of_lt hfGt
    rw [hvalTwo] at hval
    simp at hval
  apply hTwoNeZero
  calc
    (2 : ZMod f) = (j + 1) - (j - 1) := by ring
    _ = 0 := by rw [hIndex]; simp

/-- The mixed two-cycle has exactly the source and target coordinates written
in the final case of the manuscript's proof. -/
theorem negativeCarry_all_source_positive_mixed_configuration
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hNegative : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i < 0)
    (hPositive : ∀ i, 0 < sigma.u i) (j : ZMod f)
    (hPrev : pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) = -2)
    (hCurrent : pin.pinnedNiveauOneCarry ∅ hEmpty j = -1) :
    f = 2 ∧ sigma.u j = p ∧ sigma.u (j + 1) = p - 1 ∧
      sigma'.u j = p - 1 ∧ sigma'.u (j + 1) = 1 := by
  have hfEq := pin.negativeCarry_all_source_positive_transition_forces_two
    hp3 hsubset hEmpty hNegative hPositive j hPrev hCurrent
  have hFormula := pin.negativeCarry_all_source_positive_coordinate_formula
    hp3 hsubset hEmpty hNegative hPositive
  have huAt : sigma.u j = p := by
    have h := hFormula j
    rw [hCurrent] at h
    omega
  have hIndex : j + 1 = j - 1 := by
    subst f
    fin_cases j <;> decide
  have hxNext : pin.pinnedNiveauOneCarry ∅ hEmpty (j + 1) = -2 := by
    rw [hIndex]
    exact hPrev
  have huNext : sigma.u (j + 1) = p - 1 := by
    have h := hFormula (j + 1)
    rw [hxNext] at h
    omega
  have hTargetAtRaw := pin.emptyCarry_targetCoordinate_eq_abs hEmpty (j - 1)
  have hTargetAt : (sigma'.u j : Int) =
      |(sigma.u j : Int) + (p : Int) *
          pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) -
        pin.pinnedNiveauOneCarry ∅ hEmpty j| := by
    simpa only [sub_add_cancel] using hTargetAtRaw
  have huTargetAt : sigma'.u j = p - 1 := by
    rw [huAt, hPrev, hCurrent] at hTargetAt
    rw [abs_of_nonpos (by omega)] at hTargetAt
    omega
  have hTargetNext := pin.emptyCarry_targetCoordinate_eq_abs hEmpty j
  have huTargetNext : sigma'.u (j + 1) = 1 := by
    rw [huNext, hCurrent, hxNext] at hTargetNext
    rw [abs_of_nonneg (by omega)] at hTargetNext
    omega
  exact ⟨hfEq, huAt, huNext, huTargetAt, huTargetNext⟩

/-- For the mixed two-cycle coordinate configuration, rotating the
manuscript's niveau-two profile `{0, 1}` to the transition index produces a
profile that cannot be compatible with the target.  The contradiction is the
explicit doubled-profile calculation at the end of case `(-)`. -/
theorem negativeCarry_all_source_positive_mixed_witness_incompatible
    {p : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ 2} {chars : FundamentalCharacterSystem p 2 I A}
    {sigma sigma' : PhantomWeight p 2} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (j : ZMod 2)
    (huAt : sigma.u j = p) (huNext : sigma.u (j + 1) = p - 1)
    (huTargetAt : sigma'.u j = p - 1)
    (huTargetNext : sigma'.u (j + 1) = 1) :
    ∃ (J : Set (ZMod 4))
        (hComplementary : ∀ i, i ∈ J ↔ i + 2 ∉ J),
      Profile.niveauTwo J hComplementary ∉
        compatibleProfiles hp hf chars sigma sigma' := by
  fin_cases j
  · let J : Set (ZMod 4) := {0, 1}
    have hComplementary : ∀ i, i ∈ J ↔ i + 2 ∉ J := by
      dsimp only [J]
      decide
    refine ⟨J, hComplementary, ?_⟩
    intro hJ
    let x := pin.pinnedNiveauTwoCarry J hComplementary hJ
    let K := pin.niveauTwoTarget J hComplementary hJ
    let hK := pin.niveauTwoTarget_complementary J hComplementary hJ
    let e0 := (Profile.niveauTwo (f := 2) K hK).sign (0 : ZMod 4)
    let e1 := (Profile.niveauTwo (f := 2) K hK).sign (1 : ZMod 4)
    let x0 := x (0 : ZMod 4)
    let x1 := x (1 : ZMod 4)
    have he0 : e0 = -1 ∨ e0 = 1 := by
      classical
      by_cases hMem : (0 : ZMod 4) ∈ K
      · left
        simp [e0, Profile.sign, Profile.indicator, Profile.Contains,
          Profile.set, hMem]
      · right
        simp [e0, Profile.sign, Profile.indicator, Profile.Contains,
          Profile.set, hMem]
    have he1 : e1 = -1 ∨ e1 = 1 := by
      classical
      by_cases hMem : (1 : ZMod 4) ∈ K
      · left
        simp [e1, Profile.sign, Profile.indicator, Profile.Contains,
          Profile.set, hMem]
      · right
        simp [e1, Profile.sign, Profile.indicator, Profile.Contains,
          Profile.set, hMem]
    have hBound := pin.pinnedNiveauTwoCarry_abs_le_two hp3 J hComplementary hJ
    have hx0Bound : |x0| ≤ 2 := hBound 0
    have hx1Bound : |x1| ≤ 2 := hBound 1
    have hSpec := pin.pinnedNiveauTwoCarry_spec J hComplementary hJ
    have hAnti := niveauTwoCarryEquation_antiPeriodic hp hf sigma sigma' J K
      hComplementary hK hSpec
    have hAntiOne := hAnti (1 : ZMod 4)
    have hEquationZero := hSpec (0 : ZMod 4)
    have hEquationOne := hSpec (1 : ZMod 4)
    have hSourceZero : sigma.periodicU hf (0 : ZMod 4) = p := by
      simpa [PhantomWeight.periodicU, periodicIndex] using huAt
    have hSourceOne : sigma.periodicU hf (1 : ZMod 4) = p - 1 := by
      simpa [PhantomWeight.periodicU, periodicIndex] using huNext
    have hTargetZero : sigma'.periodicU hf (0 : ZMod 4) = p - 1 := by
      simpa [PhantomWeight.periodicU, periodicIndex] using huTargetAt
    have hTargetOne : sigma'.periodicU hf (1 : ZMod 4) = 1 := by
      simpa [PhantomWeight.periodicU, periodicIndex] using huTargetNext
    have hSourceSignZero :
        (Profile.niveauTwo (f := 2) J hComplementary).sign
          (0 : ZMod 4) = -1 := by
      classical
      simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, J]
    have hSourceSignOne :
        (Profile.niveauTwo (f := 2) J hComplementary).sign
          (1 : ZMod 4) = -1 := by
      classical
      simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, J]
    change x (1 + 2) = -x 1 at hAntiOne
    norm_num at hAntiOne
    have hPrevious : x (-1 : ZMod 4) = -x 1 := by
      rw [show (-1 : ZMod 4) = 3 by decide]
      exact hAntiOne
    change e0 * (sigma'.periodicU hf 0 : Int) -
        (Profile.niveauTwo (f := 2) J hComplementary).sign
          (0 : ZMod 4) *
          (sigma.periodicU hf 0 : Int) =
      (p : Int) * x (0 - 1) - x 0 at hEquationZero
    change e1 * (sigma'.periodicU hf 1 : Int) -
        (Profile.niveauTwo (f := 2) J hComplementary).sign
          (1 : ZMod 4) *
          (sigma.periodicU hf 1 : Int) =
      (p : Int) * x (1 - 1) - x 1 at hEquationOne
    norm_num at hEquationZero hEquationOne
    rw [hSourceZero, hTargetZero, hSourceSignZero, hPrevious] at hEquationZero
    rw [hSourceOne, hTargetOne, hSourceSignOne] at hEquationOne
    have hCastSub : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
    have hEquationZero' :
        e0 * ((p : Int) - 1) + (p : Int) =
          -(p : Int) * x1 - x0 := by
      dsimp only [x0, x1]
      rw [hCastSub] at hEquationZero
      linear_combination hEquationZero
    have hEquationOne' :
        e1 + ((p : Int) - 1) = (p : Int) * x0 - x1 := by
      dsimp only [x0, x1]
      rw [hCastSub] at hEquationOne
      linear_combination hEquationOne
    rcases abs_le.mp hx0Bound with ⟨hx0Lower, hx0Upper⟩
    rcases abs_le.mp hx1Bound with ⟨hx1Lower, hx1Upper⟩
    rcases he0 with he0 | he0 <;> rcases he1 with he1 | he1 <;>
      simp only [he0, he1] at hEquationZero' hEquationOne' <;>
      interval_cases x0 <;> interval_cases x1 <;> omega
  · let J : Set (ZMod 4) := {1, 2}
    have hComplementary : ∀ i, i ∈ J ↔ i + 2 ∉ J := by
      dsimp only [J]
      decide
    refine ⟨J, hComplementary, ?_⟩
    intro hJ
    let x := pin.pinnedNiveauTwoCarry J hComplementary hJ
    let K := pin.niveauTwoTarget J hComplementary hJ
    let hK := pin.niveauTwoTarget_complementary J hComplementary hJ
    let e1 := (Profile.niveauTwo (f := 2) K hK).sign (1 : ZMod 4)
    let e2 := (Profile.niveauTwo (f := 2) K hK).sign (2 : ZMod 4)
    let x1 := x (1 : ZMod 4)
    let x2 := x (2 : ZMod 4)
    have he1 : e1 = -1 ∨ e1 = 1 := by
      classical
      by_cases hMem : (1 : ZMod 4) ∈ K
      · left
        simp [e1, Profile.sign, Profile.indicator, Profile.Contains,
          Profile.set, hMem]
      · right
        simp [e1, Profile.sign, Profile.indicator, Profile.Contains,
          Profile.set, hMem]
    have he2 : e2 = -1 ∨ e2 = 1 := by
      classical
      by_cases hMem : (2 : ZMod 4) ∈ K
      · left
        simp [e2, Profile.sign, Profile.indicator, Profile.Contains,
          Profile.set, hMem]
      · right
        simp [e2, Profile.sign, Profile.indicator, Profile.Contains,
          Profile.set, hMem]
    have hBound := pin.pinnedNiveauTwoCarry_abs_le_two hp3 J hComplementary hJ
    have hx1Bound : |x1| ≤ 2 := hBound 1
    have hx2Bound : |x2| ≤ 2 := hBound 2
    have hSpec := pin.pinnedNiveauTwoCarry_spec J hComplementary hJ
    have hAnti := niveauTwoCarryEquation_antiPeriodic hp hf sigma sigma' J K
      hComplementary hK hSpec
    have hAntiZero := hAnti (0 : ZMod 4)
    have hEquationOne := hSpec (1 : ZMod 4)
    have hEquationTwo := hSpec (2 : ZMod 4)
    have hSourceOne : sigma.periodicU hf (1 : ZMod 4) = p := by
      simpa [PhantomWeight.periodicU, periodicIndex] using huAt
    have hSourceTwo : sigma.periodicU hf (2 : ZMod 4) = p - 1 := by
      simpa [PhantomWeight.periodicU, periodicIndex] using huNext
    have hTargetOne : sigma'.periodicU hf (1 : ZMod 4) = p - 1 := by
      simpa [PhantomWeight.periodicU, periodicIndex] using huTargetAt
    have hTargetTwo : sigma'.periodicU hf (2 : ZMod 4) = 1 := by
      simpa [PhantomWeight.periodicU, periodicIndex] using huTargetNext
    have hSourceSignOne :
        (Profile.niveauTwo (f := 2) J hComplementary).sign
          (1 : ZMod 4) = -1 := by
      classical
      simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, J]
    have hSourceSignTwo :
        (Profile.niveauTwo (f := 2) J hComplementary).sign
          (2 : ZMod 4) = -1 := by
      classical
      simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, J]
    change x (0 + 2) = -x 0 at hAntiZero
    norm_num at hAntiZero
    have hPrevious : x 0 = -x 2 := by omega
    change e1 * (sigma'.periodicU hf 1 : Int) -
        (Profile.niveauTwo (f := 2) J hComplementary).sign
          (1 : ZMod 4) *
          (sigma.periodicU hf 1 : Int) =
      (p : Int) * x (1 - 1) - x 1 at hEquationOne
    change e2 * (sigma'.periodicU hf 2 : Int) -
        (Profile.niveauTwo (f := 2) J hComplementary).sign
          (2 : ZMod 4) *
          (sigma.periodicU hf 2 : Int) =
      (p : Int) * x (2 - 1) - x 2 at hEquationTwo
    norm_num at hEquationOne hEquationTwo
    rw [hSourceOne, hTargetOne, hSourceSignOne, hPrevious] at hEquationOne
    rw [hSourceTwo, hTargetTwo, hSourceSignTwo] at hEquationTwo
    have hCastSub : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
    have hEquationOne' :
        e1 * ((p : Int) - 1) + (p : Int) =
          -(p : Int) * x2 - x1 := by
      dsimp only [x1, x2]
      rw [hCastSub] at hEquationOne
      linear_combination hEquationOne
    have hEquationTwo' :
        e2 + ((p : Int) - 1) = (p : Int) * x1 - x2 := by
      dsimp only [x1, x2]
      rw [hCastSub] at hEquationTwo
      linear_combination hEquationTwo
    rcases abs_le.mp hx1Bound with ⟨hx1Lower, hx1Upper⟩
    rcases abs_le.mp hx2Bound with ⟨hx2Lower, hx2Upper⟩
    rcases he1 with he1 | he1 <;> rcases he2 with he2 | he2 <;>
      simp only [he1, he2] at hEquationOne' hEquationTwo' <;>
      interval_cases x1 <;> interval_cases x2 <;> omega

/-- The mixed `-2`/`-1` carry subcase of the all-positive-source branch is
impossible under semisimple-character-set containment.  The coordinate
calculation forces the two-cycle above, whose explicit doubled profile must
both be compatible by containment and incompatible by its carry equations. -/
theorem negativeCarry_all_source_positive_mixed_impossible
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hNegative : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i < 0)
    (hPositive : ∀ i, 0 < sigma.u i) (j : ZMod f)
    (hPrev : pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) = -2)
    (hCurrent : pin.pinnedNiveauOneCarry ∅ hEmpty j = -1) :
    False := by
  rcases pin.negativeCarry_all_source_positive_mixed_configuration hp3
      hsubset hEmpty hNegative hPositive j hPrev hCurrent with
    ⟨hfEq, huAt, huNext, huTargetAt, huTargetNext⟩
  have hTargetNoncritical :
      sigma' ≠ PhantomWeight.critical p f sigma'.t := by
    intro hCritical
    have hCoordinate := congrArg (fun tau : PhantomWeight p f ↦ tau.u (j + 1))
      hCritical
    simp only [PhantomWeight.critical, PhantomWeight.constantWeight] at hCoordinate
    omega
  subst f
  rcases pin.negativeCarry_all_source_positive_mixed_witness_incompatible hp3
      j huAt huNext huTargetAt huTargetNext with
    ⟨J, hComplementary, hIncompatible⟩
  have hSource : profileCharacterPair hp hf chars sigma
        (.niveauTwo J hComplementary) ∈
      semisimpleCharacterSet hp hf chars sigma :=
    ⟨.niveauTwo J hComplementary, rfl⟩
  rcases hsubset hSource with ⟨K, hPair⟩
  have hCompatible : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma' := by
    cases K with
    | niveauOne K =>
        have hScalars := crossNiveauProfileCharacterPair_eq_implies_scalar
          hp hf chars sigma' sigma K J hComplementary hPair
        rcases noncritical_niveauTwoProfileCharacterPair_eq_niveauOne hp3 hf
            chars sigma' K hScalars.1 hTargetNoncritical with
          ⟨L, hL, hConvert⟩
        rw [mem_compatibleProfiles_iff]
        refine ⟨.niveauTwo L hL, rfl, ?_⟩
        exact hPair.symm.trans hConvert.symm
    | niveauTwo K hK =>
        rw [mem_compatibleProfiles_iff]
        exact ⟨.niveauTwo K hK, rfl, hPair.symm⟩
  exact hIncompatible hCompatible

/-- The all-positive-source subcase of the everywhere-negative branch is
exactly the Steinberg-to-Barsotti--Tate pair.  Constant `-2` carries would
make the two weights equal, while the mixed case is excluded above. -/
theorem negativeCarry_all_source_positive_classification
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hNegative : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i < 0)
    (hPositive : ∀ i, 0 < sigma.u i) (hNe : sigma ≠ sigma') :
    sigma = PhantomWeight.steinberg p f sigma.t ∧
      sigma' = PhantomWeight.barsottiTate p f (by omega) sigma.t := by
  by_cases hAllNegOne :
      ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i = -1
  · exact pin.negativeCarry_all_source_positive_neg_one_classification
      hp3 hsubset hEmpty hNegative hPositive hAllNegOne
  · by_cases hAllNegTwo :
        ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i = -2
    · rcases pin.negativeCarry_all_source_positive_neg_two_classification
          hp3 hsubset hEmpty hNegative hPositive hAllNegTwo with
        ⟨hSource, hTarget⟩
      exact (hNe (hSource.trans hTarget.symm)).elim
    · rcases pin.negativeCarry_all_source_positive_mixed_transition hp3
          hsubset hEmpty hNegative hPositive hAllNegOne hAllNegTwo with
        ⟨j, hPrev, hCurrent⟩
      exact (pin.negativeCarry_all_source_positive_mixed_impossible hp3
        hsubset hEmpty hNegative hPositive j hPrev hCurrent).elim

/-- In the everywhere-negative case, a zero at the normalized zeroth source
coordinate propagates around the whole cycle.  This is the prescribed-profile
and scalar-carry argument in the final case of `thm:preliminaries`. -/
theorem negativeCarry_zero_at_zero_implies_all_source_zero
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hMinimal : pin.IsMinimal hEmpty)
    (hNegative : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i < 0)
    (hZero : sigma.u 0 = 0) :
    ∀ i, sigma.u i = 0 := by
  classical
  rcases pin.emptyCarry_minimal_reductions hp3 hsubset hEmpty hMinimal with
    ⟨_hNoTwo, _hNoPositiveToNegative, _hNoNegativeToPositive,
      _hNoInvertibleMu, hNoInvertibleNu⟩
  have hNoZeroP : ∀ i : ZMod f,
      (sigma.u (i - 1), sigma.u i) ≠ (0, p) := by
    intro i hPair
    have hPrevZero : sigma.u (i - 1) = 0 := congrArg Prod.fst hPair
    have hCurrentP : sigma.u ((i - 1) + 1) = p := by
      simpa only [sub_add_cancel] using congrArg Prod.snd hPair
    exact (hNoInvertibleNu (i - 1) hPrevZero hCurrentP) (hNegative (i - 1))
  let interior : Set (ZMod f) := {i | 0 < sigma.u i ∧ sigma.u i < p}
  have hInterior : Profile.niveauOne interior ∈
      compatibleProfiles hp hf chars sigma sigma' :=
    niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
      hsubset interior
  have hNoOneP : ∀ i : ZMod f,
      (sigma.u i, sigma.u (i + 1)) ≠ (1, p) := by
    intro i
    exact pin.interiorProfile_negative_excludes_one_p hp3 hEmpty
      (by simpa only [interior] using hInterior) i (hNegative i)
  let endpoint : Set (ZMod f) := {i | sigma.u i = p}
  let P : Set (ZMod (2 * f)) := shiftedNiveauTwoSet hf endpoint 0
  let hComplementary : ∀ i, i ∈ P ↔ i + f ∉ P :=
    shiftedNiveauTwoSet_complementary hf endpoint 0
  have hPrescribed : ∀ k : Nat, k < f →
      ((k : ZMod (2 * f)) ∈ P ↔
        sigma.periodicU hf (k : ZMod (2 * f)) = p) := by
    intro k hk
    simp [P, shiftedNiveauTwoSet, endpoint,
      ZMod.val_natCast_of_lt (show k < 2 * f by omega),
      periodicIndex_natCast hf k hk, PhantomWeight.periodicU, hk]
  have hNotCompatible : Profile.niveauTwo P hComplementary ∉
      compatibleProfiles hp hf chars sigma sigma' :=
    pin.prescribedNiveauTwo_not_compatible hp3 hEmpty P hComplementary
      hPrescribed hZero hNoZeroP hNegative
  have hScalar :=
    niveauTwoProfileCharacterPair_isScalar_of_subset_of_not_compatible
      hp3 hf chars sigma sigma' hsubset P hComplementary hNotCompatible
  rcases niveauTwoScalarCarry hp3 hf chars sigma P hComplementary hScalar with
    ⟨y, ⟨hy, hyAnti, hyBound⟩, _hyUnique⟩
  have hBoundary := prescribedNiveauTwo_scalarCarry_zero_boundary sigma hp3 P
    hComplementary hy hyAnti hyBound hZero
  have hFirst := prescribedNiveauTwo_scalarCarry_firstHalf_zero sigma hp3 P
    hComplementary hPrescribed hy hyBound hZero hBoundary hNoOneP
  exact firstHalf_periodicU_zero_implies_all_source_zero sigma
    (fun k hk ↦ (hFirst k hk).1)

/-- In the everywhere-negative case, a zero at any cyclic source coordinate
propagates around the whole cycle.  The translated doubled profile makes the
manuscript's cyclic reindexing explicit. -/
theorem negativeCarry_zero_at_implies_all_source_zero
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hMinimal : pin.IsMinimal hEmpty)
    (hNegative : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i < 0)
    (j : ZMod f) (hZero : sigma.u j = 0) :
    ∀ i, sigma.u i = 0 := by
  classical
  letI : NeZero f := ⟨by omega⟩
  rcases pin.emptyCarry_minimal_reductions hp3 hsubset hEmpty hMinimal with
    ⟨_hNoTwo, _hNoPositiveToNegative, _hNoNegativeToPositive,
      _hNoInvertibleMu, hNoInvertibleNu⟩
  have hNoZeroP : ∀ i : ZMod f,
      (sigma.u (i - 1), sigma.u i) ≠ (0, p) := by
    intro i hPair
    have hPrevZero : sigma.u (i - 1) = 0 := congrArg Prod.fst hPair
    have hCurrentP : sigma.u ((i - 1) + 1) = p := by
      simpa only [sub_add_cancel] using congrArg Prod.snd hPair
    exact (hNoInvertibleNu (i - 1) hPrevZero hCurrentP) (hNegative (i - 1))
  let interior : Set (ZMod f) := {i | 0 < sigma.u i ∧ sigma.u i < p}
  have hInterior : Profile.niveauOne interior ∈
      compatibleProfiles hp hf chars sigma sigma' :=
    niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
      hsubset interior
  have hNoOneP : ∀ i : ZMod f,
      (sigma.u i, sigma.u (i + 1)) ≠ (1, p) := by
    intro i
    exact pin.interiorProfile_negative_excludes_one_p hp3 hEmpty
      (by simpa only [interior] using hInterior) i (hNegative i)
  let endpoint : Set (ZMod f) := {i | sigma.u i = p}
  let a : ZMod (2 * f) := (j.val : Nat)
  have hPeriodicA : periodicIndex hf a = j := by
    dsimp only [a]
    rw [periodicIndex_natCast hf j.val j.val_lt]
    exact ZMod.natCast_zmod_val j
  let P : Set (ZMod (2 * f)) := shiftedNiveauTwoSet hf endpoint a
  let hComplementary : ∀ i, i ∈ P ↔ i + f ∉ P :=
    shiftedNiveauTwoSet_complementary hf endpoint a
  have hPrescribed : ∀ k : Nat, k < f →
      (a + (k : Nat) ∈ P ↔
        sigma.periodicU hf (a + (k : Nat)) = p) := by
    intro k hk
    have hDiff : a + ((k : Nat) : ZMod (2 * f)) - a =
        (k : ZMod (2 * f)) := by ring
    have hVal : (a + ((k : Nat) : ZMod (2 * f)) - a).val = k := by
      rw [hDiff, ZMod.val_natCast_of_lt (show k < 2 * f by omega)]
    have hHalf : (a + ((k : Nat) : ZMod (2 * f)) - a).val < f := by
      rw [hVal]
      exact hk
    rw [show P = shiftedNiveauTwoSet hf endpoint a from rfl,
      mem_shiftedNiveauTwoSet, if_pos hHalf]
    simp only [endpoint, Set.mem_setOf_eq, PhantomWeight.periodicU]
  have hZeroPeriodic : sigma.periodicU hf a = 0 := by
    simpa only [PhantomWeight.periodicU, hPeriodicA] using hZero
  have hNotCompatible : Profile.niveauTwo P hComplementary ∉
      compatibleProfiles hp hf chars sigma sigma' :=
    pin.prescribedNiveauTwo_not_compatible_at hp3 hEmpty P hComplementary
      a hPrescribed hZeroPeriodic hNoZeroP hNegative
  have hScalar :=
    niveauTwoProfileCharacterPair_isScalar_of_subset_of_not_compatible
      hp3 hf chars sigma sigma' hsubset P hComplementary hNotCompatible
  rcases niveauTwoScalarCarry hp3 hf chars sigma P hComplementary hScalar with
    ⟨y, ⟨hy, hyAnti, hyBound⟩, _hyUnique⟩
  have hBoundary := prescribedNiveauTwo_scalarCarry_zero_boundary_at sigma hp3
    P hComplementary hy hyAnti hyBound a hZeroPeriodic
  have hFirst := prescribedNiveauTwo_scalarCarry_translatedFirstHalf_zero
    sigma hp3 P hComplementary a hPrescribed hy hyBound hZeroPeriodic
    hBoundary hNoOneP
  exact translatedFirstHalf_periodicU_zero_implies_all_source_zero sigma a
    (fun k hk ↦ (hFirst k hk).1)

/-- In the final all-zero-coordinate subcase of the everywhere-negative
branch, every empty-profile carry is `-1`, every target coordinate is
`p - 1`, and the pinned target profile is the full niveau-one profile. -/
theorem negativeCarry_all_source_zero_coordinates
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hNegative : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i < 0)
    (hAllZero : ∀ i, sigma.u i = 0) :
    (∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i = -1) ∧
      (∀ i, sigma'.u i = p - 1) ∧
      pin.niveauOneTarget ∅ hEmpty = Set.univ := by
  classical
  let x := pin.pinnedNiveauOneCarry ∅ hEmpty
  have hBound : ∀ i, |x i| ≤ 2 := by
    rcases pin.pinnedNiveauOneCarry_bound_or_exception hp3 ∅ hEmpty with
      hBound | hExceptional
    · exact hBound
    · rcases hExceptional with ⟨rfl, hu, hu', ht⟩
      exact False.elim
        ((exceptionalSemisimpleCharacterSets_incomparable hf chars
          sigma sigma' hu hu' ht).1 hsubset)
  have hCarry := pin.pinnedNiveauOneCarry_spec ∅ hEmpty
  have hNoNegTwo : ∀ i, x i ≠ -2 := by
    intro i hi
    have hEquation := hCarry (i + 1)
    have hNextBound := abs_le.mp (hBound (i + 1))
    change
      -2 ≤ pin.pinnedNiveauOneCarry ∅ hEmpty (i + 1) ∧
        pin.pinnedNiveauOneCarry ∅ hEmpty (i + 1) ≤ 2 at hNextBound
    have huTarget := sigma'.u_le (i + 1)
    have huTargetInt : (sigma'.u (i + 1) : Int) ≤ (p : Int) := by
      exact_mod_cast huTarget
    by_cases hMem : i + 1 ∈ pin.niveauOneTarget ∅ hEmpty
    · simp [niveauOneCarryInput, Profile.sign, Profile.indicator,
        Profile.Contains, Profile.set, hMem, hAllZero] at hEquation
      change pin.pinnedNiveauOneCarry ∅ hEmpty i = -2 at hi
      rw [hi] at hEquation
      omega
    · simp [niveauOneCarryInput, Profile.sign, Profile.indicator,
        Profile.Contains, Profile.set, hMem, hAllZero] at hEquation
      change pin.pinnedNiveauOneCarry ∅ hEmpty i = -2 at hi
      rw [hi] at hEquation
      omega
  have hAllMinusOne : ∀ i, x i = -1 := by
    intro i
    have hiBound := abs_le.mp (hBound i)
    have hiNegative := hNegative i
    have hiNotNegTwo := hNoNegTwo i
    change x i < 0 at hiNegative
    omega
  have hTargetMem : ∀ i, i ∈ pin.niveauOneTarget ∅ hEmpty := by
    intro i
    have hEquation := hCarry i
    have hPrev := hAllMinusOne (i - 1)
    have hCurrent := hAllMinusOne i
    change pin.pinnedNiveauOneCarry ∅ hEmpty (i - 1) = -1 at hPrev
    change pin.pinnedNiveauOneCarry ∅ hEmpty i = -1 at hCurrent
    rw [hPrev, hCurrent] at hEquation
    by_contra hNotMem
    simp [niveauOneCarryInput, Profile.sign, Profile.indicator,
      Profile.Contains, Profile.set, hNotMem, hAllZero] at hEquation
    omega
  have hTargetCoordinates : ∀ i, sigma'.u i = p - 1 := by
    intro i
    have hEquation := hCarry i
    have hPrev := hAllMinusOne (i - 1)
    have hCurrent := hAllMinusOne i
    change pin.pinnedNiveauOneCarry ∅ hEmpty (i - 1) = -1 at hPrev
    change pin.pinnedNiveauOneCarry ∅ hEmpty i = -1 at hCurrent
    rw [hPrev, hCurrent] at hEquation
    simp [niveauOneCarryInput, Profile.sign, Profile.indicator,
      Profile.Contains, Profile.set, hTargetMem i, hAllZero] at hEquation
    omega
  refine ⟨hAllMinusOne, hTargetCoordinates, ?_⟩
  ext i
  simp [hTargetMem i]

/-- The all-zero-coordinate subcase of the everywhere-negative branch is the
unramified-to-critical pair with the same determinant parameter. -/
theorem negativeCarry_all_source_zero_classification
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hNegative : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i < 0)
    (hAllZero : ∀ i, sigma.u i = 0) :
    sigma = PhantomWeight.unramified p f sigma.t ∧
      sigma' = PhantomWeight.critical p f sigma.t := by
  classical
  rcases pin.negativeCarry_all_source_zero_coordinates hp3 hsubset hEmpty
      hNegative hAllZero with ⟨_hCarry, hTargetCoordinates, hTargetFull⟩
  have hSource : sigma = PhantomWeight.unramified p f sigma.t := by
    apply PhantomWeight.ext
    · funext i
      simp [PhantomWeight.unramified, PhantomWeight.constantWeight, hAllZero i]
    · rfl
  have hTarget : sigma' = PhantomWeight.critical p f sigma'.t := by
    apply PhantomWeight.ext
    · funext i
      simp only [PhantomWeight.critical, PhantomWeight.constantWeight]
      exact hTargetCoordinates i
    · rfl
  have hPair :
      profileCharacterPair hp hf chars sigma (.niveauOne ∅) =
        profileCharacterPair hp hf chars sigma' (.niveauOne Set.univ) := by
    have hPair' := pin.target_pair_eq (.niveauOne (∅ : Set (ZMod f))) hEmpty
    rw [pin.niveauOneTarget_spec ∅ hEmpty, hTargetFull] at hPair'
    exact hPair'
  have hCongruence := niveauOneProfileSum_congr_left_of_pair_eq hp hf chars
    sigma sigma' ∅ Set.univ hPair
  have hTargetSum := critical_niveauOneProfileSum_univ_eq_zero hp3 hf sigma'.t
  rw [hTarget] at hCongruence
  rw [hTargetSum] at hCongruence
  have htDifference : sigma'.t - sigma.t = 0 := by
    simpa [niveauOneProfileSum] using hCongruence.symm
  have ht : sigma'.t = sigma.t := sub_eq_zero.mp htDifference
  exact ⟨hSource, hTarget.trans (by rw [ht])⟩

/-- The normalized one-zero-coordinate subcase of the everywhere-negative
branch has exactly the manuscript's unramified-to-critical classification. -/
theorem negativeCarry_zero_at_zero_classification
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hMinimal : pin.IsMinimal hEmpty)
    (hNegative : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i < 0)
    (hZero : sigma.u 0 = 0) :
    sigma = PhantomWeight.unramified p f sigma.t ∧
      sigma' = PhantomWeight.critical p f sigma.t := by
  apply pin.negativeCarry_all_source_zero_classification hp3 hsubset hEmpty
    hNegative
  exact pin.negativeCarry_zero_at_zero_implies_all_source_zero hp3 hsubset
    hEmpty hMinimal hNegative hZero

/-- A zero at any cyclic source coordinate in the everywhere-negative branch
gives the unramified-to-critical pair. -/
theorem negativeCarry_zero_at_classification
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hMinimal : pin.IsMinimal hEmpty)
    (hNegative : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i < 0)
    (j : ZMod f) (hZero : sigma.u j = 0) :
    sigma = PhantomWeight.unramified p f sigma.t ∧
      sigma' = PhantomWeight.critical p f sigma.t := by
  apply pin.negativeCarry_all_source_zero_classification hp3 hsubset hEmpty
    hNegative
  exact pin.negativeCarry_zero_at_implies_all_source_zero hp3 hsubset hEmpty
    hMinimal hNegative j hZero

/-- The complete everywhere-negative bullet of `thm:preliminaries`: the
source either has all positive coordinates and is Steinberg, or has a zero
coordinate and is unramified. -/
-- KLSposet.Pinning.negativeCarry_classification formalizes \label{thm:preliminaries} in poset.tex.
theorem negativeCarry_classification
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hMinimal : pin.IsMinimal hEmpty)
    (hNegative : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i < 0)
    (hNe : sigma ≠ sigma') :
    (sigma = PhantomWeight.unramified p f sigma.t ∧
        sigma' = PhantomWeight.critical p f sigma.t) ∨
      (sigma = PhantomWeight.steinberg p f sigma.t ∧
        sigma' = PhantomWeight.barsottiTate p f (by omega) sigma.t) := by
  by_cases hPositive : ∀ i, 0 < sigma.u i
  · exact Or.inr (pin.negativeCarry_all_source_positive_classification
      hp3 hsubset hEmpty hNegative hPositive hNe)
  · push_neg at hPositive
    rcases hPositive with ⟨j, hj⟩
    have hZero : sigma.u j = 0 := by omega
    exact Or.inl (pin.negativeCarry_zero_at_classification hp3 hsubset hEmpty
      hMinimal hNegative j hZero)

/-- The four preliminary reductions for a distinct pinned containment,
assembled under the standing minimality hypothesis of the manuscript's six
alternatives section.  Natural `length` parameters represent the finite
integer intervals used in cases (P) and (N.b). -/
-- KLSposet.Pinning.preliminaries formalizes \label{thm:preliminaries} in poset.tex.
theorem preliminaries
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hMinimal : pin.IsMinimal hEmpty) (hNe : sigma ≠ sigma') :
    ((∀ i, 0 < pin.pinnedNiveauOneCarry ∅ hEmpty i) →
      ∃ t : ZMod (p ^ f - 1),
        (sigma = PhantomWeight.unramified p f t ∧
            sigma' = PhantomWeight.critical p f t) ∨
          (sigma = PhantomWeight.barsottiTate p f (by omega) t ∧
            sigma' = PhantomWeight.steinberg p f t)) ∧
    (∀ j : ZMod f,
      pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) ≤ 0 →
      0 < pin.pinnedNiveauOneCarry ∅ hEmpty j →
      ∃ length : Nat,
        (∀ k : Nat, k ≤ length →
          0 < pin.pinnedNiveauOneCarry ∅ hEmpty (j + (k : ZMod f))) ∧
        pin.pinnedNiveauOneCarry ∅ hEmpty
          (j + ((length + 1 : Nat) : ZMod f)) = 0 ∧
        ∀ k : Nat, 1 ≤ k → k ≤ length + 1 →
          sigma.u (j + (k : ZMod f)) = 0) ∧
    (∀ j : ZMod f,
      (∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i ≤ 0) →
      pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) = 0 →
      pin.pinnedNiveauOneCarry ∅ hEmpty j < 0 →
      ¬ NegativeStringToPositive
        (pin.pinnedNiveauOneCarry ∅ hEmpty) sigma.u j →
      sigma.u (j + 1) = 0) ∧
    ((∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i < 0) →
      ∃ t : ZMod (p ^ f - 1),
        (sigma = PhantomWeight.unramified p f t ∧
            sigma' = PhantomWeight.critical p f t) ∨
          (sigma = PhantomWeight.steinberg p f t ∧
            sigma' = PhantomWeight.barsottiTate p f (by omega) t)) := by
  refine ⟨pin.positiveCarry_classification hp3 hsubset hEmpty hMinimal, ?_, ?_, ?_⟩
  · intro j hPrev hCurrent
    exact pin.positiveBoundary_zeroString hp3 hsubset hEmpty hMinimal j
      hPrev hCurrent
  · intro j hAllNonpositive hPrev hCurrent hNoPositive
    have hSingleton : Profile.niveauOne ({j} : Set (ZMod f)) ∈
        compatibleProfiles hp hf chars sigma sigma' :=
      niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
        hsubset {j}
    exact pin.negativeBoundary_noPositive_successor_zero hp3 hsubset hEmpty j
      hSingleton hPrev hAllNonpositive hCurrent hNoPositive
  · intro hNegative
    exact ⟨sigma.t, pin.negativeCarry_classification hp3 hsubset hEmpty
      hMinimal hNegative hNe⟩

/-- Under a minimal pinning, equality of the source and target is equivalent
to vanishing of every empty-profile carry.  The forward implication compares
with the identity pinning of the equal weight; the reverse implication is the
all-zero-carry identification. -/
theorem eq_iff_pinnedEmptyCarry_eq_zero
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hMinimal : pin.IsMinimal hEmpty) :
    sigma = sigma' ↔
      ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i = 0 := by
  classical
  letI : NeZero f := ⟨by omega⟩
  constructor
  · intro hEq
    subst sigma'
    have hSelfEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
        compatibleProfiles hp hf chars sigma sigma := by
      rw [mem_compatibleProfiles_iff]
      exact ⟨.niveauOne ∅, rfl, rfl⟩
    let other : Pinning hp hf chars sigma sigma :=
      fixedProfilePinning (.niveauOne ∅) (.niveauOne ∅) rfl rfl
    have hOtherTarget : other.niveauOneTarget ∅ hSelfEmpty = ∅ := by
      have hs := other.niveauOneTarget_spec ∅ hSelfEmpty
      rw [fixedProfilePinning_target (.niveauOne ∅) hSelfEmpty
        (.niveauOne ∅) rfl rfl] at hs
      injection hs with h
      exact h.symm
    have hZeroEquation : CarryEquation p
        (niveauOneCarryInput sigma sigma ∅ ∅) (fun _ ↦ 0) := by
      intro i
      simp [niveauOneCarryInput, Profile.sign, Profile.indicator,
        Profile.Contains, Profile.set]
    have hOtherEquation := other.pinnedNiveauOneCarry_spec ∅ hSelfEmpty
    rw [hOtherTarget] at hOtherEquation
    have hOtherCarry : other.pinnedNiveauOneCarry ∅ hSelfEmpty = fun _ ↦ 0 :=
      (niveauOneCarryEquation_existsUnique_of_pair_eq hp hf chars sigma sigma
        ∅ ∅ rfl).unique hOtherEquation hZeroEquation
    have hOtherCost : other.emptyCarryCost hSelfEmpty = 0 := by
      simp [emptyCarryCost, hOtherCarry]
    have hCostLe := hMinimal sigma
      ((PhantomWeight.equivalent_isEquivalence (by omega) hf).refl sigma)
      other hSelfEmpty
    have hCostZero : pin.emptyCarryCost hEmpty = 0 := by
      omega
    have hSumZero :
        (∑ i : ZMod f,
          Int.natAbs (pin.pinnedNiveauOneCarry ∅ hEmpty i)) = 0 := by
      simpa [emptyCarryCost] using hCostZero
    intro i
    have hTermLe :
        Int.natAbs (pin.pinnedNiveauOneCarry ∅ hEmpty i) ≤
          ∑ k : ZMod f,
            Int.natAbs (pin.pinnedNiveauOneCarry ∅ hEmpty k) := by
      exact Finset.single_le_sum
        (f := fun k : ZMod f ↦
          Int.natAbs (pin.pinnedNiveauOneCarry ∅ hEmpty k))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hTermZero :
        Int.natAbs (pin.pinnedNiveauOneCarry ∅ hEmpty i) = 0 := by
      rw [hSumZero] at hTermLe
      omega
    exact Int.natAbs_eq_zero.mp hTermZero
  · intro hZero
    by_contra hNe
    exact pin.pinnedEmptyCarry_not_all_zero hEmpty hNe hZero

/-- For a proper containment into a critical target, the empty-profile carry
is identically `1` or identically `-1`. -/
-- KLSposet.Pinning.criticalTarget_distinct_emptyCarry_constant formalizes \label{rem:key-critical} in poset.tex.
theorem criticalTarget_distinct_emptyCarry_constant
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (t : ZMod (p ^ f - 1))
    (hCritical : sigma' = PhantomWeight.critical p f t)
    (hNe : sigma ≠ sigma') :
    (∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i = 1) ∨
      (∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i = -1) := by
  classical
  subst sigma'
  have hScalar : sigma = PhantomWeight.unramified p f t := by
    rcases criticalTarget_subset_classification hp3 hf chars sigma t hsubset with
      hScalar | hCriticalSource
    · exact hScalar
    · exact False.elim (hNe hCriticalSource)
  subst sigma
  let x : ZMod f → Int := pin.pinnedNiveauOneCarry ∅ hEmpty
  have hBound : ∀ i, |x i| ≤ 2 := by
    rcases pin.pinnedNiveauOneCarry_bound_or_exception hp3 ∅ hEmpty with
      hBound | hExceptional
    · exact hBound
    · rcases hExceptional with ⟨_hpEq, hu, _hu', _ht⟩
      have h := hu 0
      simp [PhantomWeight.unramified, PhantomWeight.constantWeight] at h
  have hpSub : (((p - 1 : Nat) : Int)) = (p : Int) - 1 := by
    omega
  have hEquation (i : ZMod f) :
      ((if i ∈ pin.niveauOneTarget ∅ hEmpty then -1 else 1) : Int) *
          ((p : Int) - 1) =
        (p : Int) * x (i - 1) - x i := by
    have hi := pin.pinnedNiveauOneCarry_spec ∅ hEmpty i
    simpa [x, niveauOneCarryInput, Profile.sign, Profile.indicator,
      Profile.Contains, Profile.set, PhantomWeight.unramified,
      PhantomWeight.critical, PhantomWeight.constantWeight, hpSub] using hi
  have hNonzero (i : ZMod f) : x i ≠ 0 := by
    intro hiZero
    have hi := hEquation i
    have hPrevBound := abs_le.mp (hBound (i - 1))
    by_cases hiMem : i ∈ pin.niveauOneTarget ∅ hEmpty
    · simp [hiMem, hiZero] at hi
      have hPrevLow : -2 ≤ x (i - 1) := hPrevBound.1
      have hPrevHigh : x (i - 1) ≤ 2 := hPrevBound.2
      interval_cases hPrev : x (i - 1) <;> nlinarith
    · simp [hiMem, hiZero] at hi
      have hPrevLow : -2 ≤ x (i - 1) := hPrevBound.1
      have hPrevHigh : x (i - 1) ≤ 2 := hPrevBound.2
      interval_cases hPrev : x (i - 1) <;> nlinarith
  have hNotTwo (i : ZMod f) : x i ≠ 2 := by
    intro hiTwo
    have hi := hEquation (i + 1)
    have hNextBound := abs_le.mp (hBound (i + 1))
    have hIndex : i + 1 - 1 = i := by ring
    rw [hIndex, hiTwo] at hi
    by_cases hiMem : i + 1 ∈ pin.niveauOneTarget ∅ hEmpty
    · simp [hiMem] at hi
      nlinarith
    · simp [hiMem] at hi
      nlinarith
  have hNotNegTwo (i : ZMod f) : x i ≠ -2 := by
    intro hiNegTwo
    have hi := hEquation (i + 1)
    have hNextBound := abs_le.mp (hBound (i + 1))
    have hIndex : i + 1 - 1 = i := by ring
    rw [hIndex, hiNegTwo] at hi
    by_cases hiMem : i + 1 ∈ pin.niveauOneTarget ∅ hEmpty
    · simp [hiMem] at hi
      nlinarith
    · simp [hiMem] at hi
      nlinarith
  have hUnit (i : ZMod f) : x i = 1 ∨ x i = -1 := by
    have hiBound := abs_le.mp (hBound i)
    have hiNonzero := hNonzero i
    have hiNotTwo := hNotTwo i
    have hiNotNegTwo := hNotNegTwo i
    omega
  have hPred (i : ZMod f) : x (i - 1) = x i := by
    have hi := hEquation i
    rcases hUnit (i - 1) with hPrev | hPrev <;>
      rcases hUnit i with hCurrent | hCurrent <;>
      rw [hPrev, hCurrent] at hi
    all_goals
      by_cases hiMem : i ∈ pin.niveauOneTarget ∅ hEmpty
      · simp [hiMem] at hi
        nlinarith
      · simp [hiMem] at hi
        nlinarith
  have hConst : ∀ i, x i = x 0 :=
    cyclicFunction_eq_const_of_pred_eq (by omega) hPred
  rcases hUnit 0 with hOne | hMinusOne
  · left
    intro i
    change x i = 1
    rw [hConst i, hOne]
  · right
    intro i
    change x i = -1
    rw [hConst i, hMinusOne]

/-- A zero source coordinate together with a zero empty-profile carry rules
out a critical target. -/
-- KLSposet.Pinning.zero_source_and_zero_emptyCarry_target_not_critical formalizes \label{rem:key-critical} in poset.tex.
theorem zero_source_and_zero_emptyCarry_target_not_critical
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hsubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (j j' : ZMod f) (hu : sigma.u j = 0)
    (hx : pin.pinnedNiveauOneCarry ∅ hEmpty j' = 0) :
    ∀ t : ZMod (p ^ f - 1), sigma' ≠ PhantomWeight.critical p f t := by
  intro t hCritical
  have hNe : sigma ≠ sigma' := by
    intro hEq
    have hCoordinate := congrArg (fun tau : PhantomWeight p f ↦ tau.u j)
      (hEq.trans hCritical)
    simp [PhantomWeight.critical, PhantomWeight.constantWeight, hu] at hCoordinate
    omega
  rcases pin.criticalTarget_distinct_emptyCarry_constant hp3 hsubset hEmpty t
      hCritical hNe with hOne | hMinusOne
  · rw [hOne j'] at hx
    omega
  · rw [hMinusOne j'] at hx
    omega

end Pinning

/-- One of the three local phantom-weight operations used in the four middle
cases of `thm:key`. -/
inductive PhantomOperation where
  | mu
  | theta
  | nu
deriving DecidableEq

/-- The coordinate validity condition for a local phantom-weight operation. -/
def PhantomOperation.Valid {p f : Nat} (op : PhantomOperation)
    (sigma : PhantomWeight p f) (j : ZMod f) : Prop :=
  match op with
  | .mu => sigma.MuValid j
  | .theta => sigma.ThetaValid j
  | .nu => sigma.NuValid j

/-- An operation is invertible exactly in the two coordinate configurations
identified in the manuscript; `theta` is never invertible. -/
def PhantomOperation.Invertible {p f : Nat} (op : PhantomOperation)
    (sigma : PhantomWeight p f) (j : ZMod f) : Prop :=
  match op with
  | .mu => sigma.u j = 1 ∧ sigma.u (j + 1) = 0
  | .theta => False
  | .nu => sigma.u j = 0 ∧ sigma.u (j + 1) = p

/-- The operation is simultaneously valid and non-invertible. -/
def PhantomOperation.ValidNoninvertible {p f : Nat} (op : PhantomOperation)
    (sigma : PhantomWeight p f) (j : ZMod f) : Prop :=
  op.Valid sigma j ∧ ¬ op.Invertible sigma j

namespace Pinning

/-- In case (P.a), positivity of the source coordinate gives validity of
`mu_j`, while minimality excludes its invertible coordinate pattern. -/
-- KLSposet.Pinning.positiveBoundaryPositive_mu_validNoninvertible formalizes \label{rem:crucial} in poset.tex.
theorem positiveBoundaryPositive_mu_validNoninvertible
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hMinimal : pin.IsMinimal hEmpty) (j : ZMod f)
    (huPositive : 0 < sigma.u j) (huNext : sigma.u (j + 1) = 0)
    (hxPositive : 0 < pin.pinnedNiveauOneCarry ∅ hEmpty j) :
    PhantomOperation.ValidNoninvertible .mu sigma j := by
  refine ⟨⟨huPositive, huNext⟩, ?_⟩
  intro hInvertible
  exact (pin.minimal_emptyCarry_excludes_invertible_mu hEmpty hMinimal j
    hInvertible.1 huNext) hxPositive

/-- In case (P.b), the two zero coordinates give validity of `theta_j`; the
operation is non-invertible by definition. -/
-- KLSposet.Pinning.positiveBoundaryZero_theta_validNoninvertible formalizes \label{rem:crucial} in poset.tex.
theorem positiveBoundaryZero_theta_validNoninvertible
    {p f : Nat} {sigma : PhantomWeight p f} (hp : 2 ≤ p) (j : ZMod f)
    (hu : sigma.u j = 0) (huNext : sigma.u (j + 1) = 0) :
    PhantomOperation.ValidNoninvertible .theta sigma j := by
  refine ⟨⟨?_, huNext⟩, ?_⟩
  · omega
  · simp [PhantomOperation.Invertible]

/-- In case (N.a), the zero source coordinate gives validity of `nu_j`, and
minimality excludes the only invertible successor coordinate. -/
-- KLSposet.Pinning.negativeStringEnd_nu_validNoninvertible formalizes \label{rem:crucial} in poset.tex.
theorem negativeStringEnd_nu_validNoninvertible
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hMinimal : pin.IsMinimal hEmpty) (j : ZMod f)
    (hu : sigma.u j = 0)
    (hxNegative : pin.pinnedNiveauOneCarry ∅ hEmpty j < 0) :
    PhantomOperation.ValidNoninvertible .nu sigma j := by
  refine ⟨hu, ?_⟩
  rintro ⟨_, huNext⟩
  exact (pin.minimal_emptyCarry_excludes_invertible_nu hEmpty hMinimal j
    hu huNext) hxNegative

/-- In case (N.b), the carry equation and the target-coordinate bound force
`u_j < p`; together with the successor zero this makes `theta_j` valid, and
`theta_j` is non-invertible by definition. -/
-- KLSposet.Pinning.negativeBoundary_theta_validNoninvertible formalizes \label{rem:crucial} in poset.tex.
theorem negativeBoundary_theta_validNoninvertible
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (j : ZMod f)
    (hPrev : pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) = 0)
    (hCurrent : pin.pinnedNiveauOneCarry ∅ hEmpty j < 0)
    (huNext : sigma.u (j + 1) = 0) :
    PhantomOperation.ValidNoninvertible .theta sigma j := by
  have huBound :=
    (pin.negativeBoundary_emptyCarry_coordinate hEmpty j hPrev hCurrent).2.2
  refine ⟨⟨?_, huNext⟩, ?_⟩
  · exact_mod_cast (show (sigma.u j : Int) < (p : Int) by omega)
  · simp [PhantomOperation.Invertible]

end Pinning

end KLSposet
