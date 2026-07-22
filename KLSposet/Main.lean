import KLSposet.StrictOperations

set_option autoImplicit false

namespace KLSposet

/-- One invertible generating operation preserves the semisimple character
set.  The reverse inclusion uses the explicitly constructed inverse
operation. -/
theorem semisimpleCharacterSet_eq_of_invertibleStep
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    {sigma tau : PhantomWeight p f}
    (hStep : PhantomWeight.InvertibleStep (by omega) hf sigma tau) :
    semisimpleCharacterSet hp hf chars sigma =
      semisimpleCharacterSet hp hf chars tau := by
  rcases hStep with ⟨j, valid, huj, rfl⟩ | ⟨j, valid, huj1, rfl⟩
  · apply Set.Subset.antisymm
    · exact mu_semisimpleCharacterSet_subset hp hf chars sigma j valid
    · rcases sigma.nu_mu_inverse (by omega) hf j huj valid.2 with
        ⟨_validMu, validNu, hInverse⟩
      have hSubset := nu_semisimpleCharacterSet_subset hp hf chars
        (sigma.mu hf j valid) j validNu
      simpa only [hInverse] using hSubset
  · apply Set.Subset.antisymm
    · exact nu_semisimpleCharacterSet_subset hp hf chars sigma j valid
    · rcases sigma.mu_nu_inverse (by omega) hf j valid huj1 with
        ⟨_validNu, validMu, hInverse⟩
      have hSubset := mu_semisimpleCharacterSet_subset hp hf chars
        (sigma.nu (by omega) hf j valid) j validMu
      simpa only [hInverse] using hSubset

/-- Equivalent phantom weights have equal semisimple character sets. -/
-- KLSposet.semisimpleCharacterSet_eq_of_equivalent formalizes \label{thm:Zss-in-phantom} in poset.tex.
theorem semisimpleCharacterSet_eq_of_equivalent
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    {sigma tau : PhantomWeight p f}
    (hEquivalent : PhantomWeight.Equivalent (by omega) hf sigma tau) :
    semisimpleCharacterSet hp hf chars sigma =
      semisimpleCharacterSet hp hf chars tau := by
  induction hEquivalent with
  | rel sigma tau hStep =>
      exact semisimpleCharacterSet_eq_of_invertibleStep hp hf chars hStep
  | refl sigma => rfl
  | symm sigma tau _ ih => exact ih.symm
  | trans sigma tau upsilon _ _ ihSigmaTau ihTauUpsilon =>
      exact ihSigmaTau.trans ihTauUpsilon

/-- Shift every profile one step backward around its cyclic index set. -/
def Profile.predecessorShift {f : Nat} : Profile f → Profile f
  | .niveauOne J => .niveauOne {i | i + 1 ∈ J}
  | .niveauTwo J hJ => .niveauTwo {i | i + 1 ∈ J} (by
      intro i
      simpa only [Set.mem_setOf_eq, add_assoc, add_left_comm, add_comm] using hJ (i + 1))

/-- Shift every profile one step forward around its cyclic index set. -/
def Profile.successorShift {f : Nat} : Profile f → Profile f
  | .niveauOne J => .niveauOne {i | i - 1 ∈ J}
  | .niveauTwo J hJ => .niveauTwo {i | i - 1 ∈ J} (by
      intro i
      simpa only [Set.mem_setOf_eq, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        using hJ (i - 1))

/-- At niveau one, a Steinberg profile sum is the corresponding backward-shifted
Barsotti--Tate profile sum. -/
theorem niveauOneProfileSum_steinberg_eq_barsottiTate_predecessorShift
    {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f) (t : ZMod (p ^ f - 1))
    (J : Set (ZMod f)) :
    niveauOneProfileSum hf (PhantomWeight.steinberg p f t) J =
      niveauOneProfileSum hf (PhantomWeight.barsottiTate p f (by omega) t)
        {i | i + 1 ∈ J} := by
  letI : NeZero f := ⟨by omega⟩
  classical
  rw [niveauOneProfileSum, niveauOneProfileSum]
  symm
  let e : Equiv.Perm (ZMod f) := Equiv.addRight (1 : ZMod f)
  apply Finset.sum_equiv e
  · intro i
    simp [e]
  · intro i hi
    simp only [PhantomWeight.barsottiTate, PhantomWeight.steinberg,
      PhantomWeight.constantWeight, Nat.cast_one, one_mul]
    exact (niveauOneFundamentalExponent_succ p f (by omega) hf i).symm

/-- At niveau two, a Steinberg profile sum is the corresponding backward-shifted
Barsotti--Tate profile sum. -/
theorem niveauTwoProfileSum_steinberg_eq_barsottiTate_predecessorShift
    {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f) (t : ZMod (p ^ f - 1))
    (J : Set (ZMod (2 * f))) :
    niveauTwoProfileSum hf (PhantomWeight.steinberg p f t) J =
      niveauTwoProfileSum hf (PhantomWeight.barsottiTate p f (by omega) t)
        {i | i + 1 ∈ J} := by
  letI : NeZero (2 * f) := ⟨by omega⟩
  classical
  rw [niveauTwoProfileSum, niveauTwoProfileSum]
  symm
  let e : Equiv.Perm (ZMod (2 * f)) := Equiv.addRight (1 : ZMod (2 * f))
  apply Finset.sum_equiv e
  · intro i
    simp [e]
  · intro i hi
    simp only [PhantomWeight.periodicU, PhantomWeight.barsottiTate,
      PhantomWeight.steinberg, PhantomWeight.constantWeight, Nat.cast_one, one_mul]
    exact (niveauTwoFundamentalExponent_succ p f (by omega) hf i).symm

/-- The inverse niveau-one reindexing, from Barsotti--Tate to Steinberg. -/
theorem niveauOneProfileSum_barsottiTate_eq_steinberg_successorShift
    {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f) (t : ZMod (p ^ f - 1))
    (J : Set (ZMod f)) :
    niveauOneProfileSum hf (PhantomWeight.barsottiTate p f (by omega) t) J =
      niveauOneProfileSum hf (PhantomWeight.steinberg p f t) {i | i - 1 ∈ J} := by
  simpa only [Set.mem_setOf_eq, add_sub_cancel_right] using
    (niveauOneProfileSum_steinberg_eq_barsottiTate_predecessorShift hp hf t
      {i | i - 1 ∈ J}).symm

/-- The inverse niveau-two reindexing, from Barsotti--Tate to Steinberg. -/
theorem niveauTwoProfileSum_barsottiTate_eq_steinberg_successorShift
    {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f) (t : ZMod (p ^ f - 1))
    (J : Set (ZMod (2 * f))) :
    niveauTwoProfileSum hf (PhantomWeight.barsottiTate p f (by omega) t) J =
      niveauTwoProfileSum hf (PhantomWeight.steinberg p f t) {i | i - 1 ∈ J} := by
  simpa only [Set.mem_setOf_eq, add_sub_cancel_right] using
    (niveauTwoProfileSum_steinberg_eq_barsottiTate_predecessorShift hp hf t
      {i | i - 1 ∈ J}).symm

/-- The exponent pair of a Steinberg profile is the exponent pair of its
backward-shifted Barsotti--Tate profile. -/
theorem profileCharacterExponents_steinberg_eq_barsottiTate_predecessorShift
    {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f) (t : ZMod (p ^ f - 1))
    (J : Profile f) :
    profileCharacterExponents hf (PhantomWeight.steinberg p f t) J =
      profileCharacterExponents hf
        (PhantomWeight.barsottiTate p f (by omega) t) J.predecessorShift := by
  cases J with
  | niveauOne J =>
      simp only [profileCharacterExponents, Profile.predecessorShift,
        PhantomWeight.steinberg, PhantomWeight.barsottiTate, PhantomWeight.constantWeight]
      congr 2
      · exact niveauOneProfileSum_steinberg_eq_barsottiTate_predecessorShift hp hf t J
      · simpa only [Set.mem_compl_iff, Set.mem_setOf_eq] using
          niveauOneProfileSum_steinberg_eq_barsottiTate_predecessorShift hp hf t Jᶜ
  | niveauTwo J hJ =>
      simp only [profileCharacterExponents, Profile.predecessorShift,
        PhantomWeight.steinberg, PhantomWeight.barsottiTate, PhantomWeight.constantWeight]
      congr 2
      · exact niveauTwoProfileSum_steinberg_eq_barsottiTate_predecessorShift hp hf t J
      · simpa only [Set.mem_compl_iff, Set.mem_setOf_eq] using
          niveauTwoProfileSum_steinberg_eq_barsottiTate_predecessorShift hp hf t Jᶜ

/-- The exponent pair of a Barsotti--Tate profile is the exponent pair of its
forward-shifted Steinberg profile. -/
theorem profileCharacterExponents_barsottiTate_eq_steinberg_successorShift
    {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f) (t : ZMod (p ^ f - 1))
    (J : Profile f) :
    profileCharacterExponents hf
        (PhantomWeight.barsottiTate p f (by omega) t) J =
      profileCharacterExponents hf (PhantomWeight.steinberg p f t) J.successorShift := by
  cases J with
  | niveauOne J =>
      simp only [profileCharacterExponents, Profile.successorShift,
        PhantomWeight.steinberg, PhantomWeight.barsottiTate, PhantomWeight.constantWeight]
      congr 2
      · exact niveauOneProfileSum_barsottiTate_eq_steinberg_successorShift hp hf t J
      · simpa only [Set.mem_compl_iff, Set.mem_setOf_eq] using
          niveauOneProfileSum_barsottiTate_eq_steinberg_successorShift hp hf t Jᶜ
  | niveauTwo J hJ =>
      simp only [profileCharacterExponents, Profile.successorShift,
        PhantomWeight.steinberg, PhantomWeight.barsottiTate, PhantomWeight.constantWeight]
      congr 2
      · exact niveauTwoProfileSum_barsottiTate_eq_steinberg_successorShift hp hf t J
      · simpa only [Set.mem_compl_iff, Set.mem_setOf_eq] using
          niveauTwoProfileSum_barsottiTate_eq_steinberg_successorShift hp hf t Jᶜ

/-- Shifting a Steinberg profile backward gives the same actual ordered
character pair for the Barsotti--Tate weight. -/
theorem profileCharacterPair_steinberg_eq_barsottiTate_predecessorShift
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 2 ≤ p) (hf : 2 ≤ f) (chars : FundamentalCharacterSystem p f I A)
    (t : ZMod (p ^ f - 1)) (J : Profile f) :
    profileCharacterPair hp hf chars (PhantomWeight.steinberg p f t) J =
      profileCharacterPair hp hf chars
        (PhantomWeight.barsottiTate p f (by omega) t) J.predecessorShift := by
  rw [profileCharacterPair_eq_realize_exponents,
    profileCharacterPair_eq_realize_exponents,
    profileCharacterExponents_steinberg_eq_barsottiTate_predecessorShift hp hf t J]

/-- Shifting a Barsotti--Tate profile forward gives the same actual ordered
character pair for the Steinberg weight. -/
theorem profileCharacterPair_barsottiTate_eq_steinberg_successorShift
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 2 ≤ p) (hf : 2 ≤ f) (chars : FundamentalCharacterSystem p f I A)
    (t : ZMod (p ^ f - 1)) (J : Profile f) :
    profileCharacterPair hp hf chars
        (PhantomWeight.barsottiTate p f (by omega) t) J =
      profileCharacterPair hp hf chars (PhantomWeight.steinberg p f t) J.successorShift := by
  rw [profileCharacterPair_eq_realize_exponents,
    profileCharacterPair_eq_realize_exponents,
    profileCharacterExponents_barsottiTate_eq_steinberg_successorShift hp hf t J]

/-- The exceptional Barsotti--Tate and Steinberg phantom weights with the same
determinant exponent have equal semisimple character sets. -/
-- KLSposet.barsottiTate_semisimpleCharacterSet_eq_steinberg formalizes \label{thm:Zss-in-phantom} in poset.tex.
theorem barsottiTate_semisimpleCharacterSet_eq_steinberg
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 2 ≤ p) (hf : 2 ≤ f) (chars : FundamentalCharacterSystem p f I A)
    (t : ZMod (p ^ f - 1)) :
    semisimpleCharacterSet hp hf chars
        (PhantomWeight.barsottiTate p f (by omega) t) =
      semisimpleCharacterSet hp hf chars (PhantomWeight.steinberg p f t) := by
  apply Set.Subset.antisymm
  · rintro rho ⟨J, rfl⟩
    exact ⟨J.successorShift,
      (profileCharacterPair_barsottiTate_eq_steinberg_successorShift
        hp hf chars t J).symm⟩
  · rintro rho ⟨J, rfl⟩
    exact ⟨J.predecessorShift,
      (profileCharacterPair_steinberg_eq_barsottiTate_predecessorShift
        hp hf chars t J).symm⟩

/-- The forward implication in part (i) of the main theorem: equivalent
phantom weights, as well as the exceptional Barsotti--Tate/Steinberg pair,
have equal semisimple character sets. -/
-- KLSposet.semisimpleCharacterSet_eq_of_equivalent_or_barsottiTate_steinberg formalizes \label{thm:Zss-in-phantom} in poset.tex.
theorem semisimpleCharacterSet_eq_of_equivalent_or_barsottiTate_steinberg
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    {sigma sigma' : PhantomWeight p f}
    (hClassification :
      PhantomWeight.Equivalent (by omega) hf sigma sigma' ∨
        ∃ t : ZMod (p ^ f - 1),
          (sigma = PhantomWeight.barsottiTate p f (by omega) t ∧
              sigma' = PhantomWeight.steinberg p f t) ∨
            (sigma = PhantomWeight.steinberg p f t ∧
              sigma' = PhantomWeight.barsottiTate p f (by omega) t)) :
    semisimpleCharacterSet hp hf chars sigma =
      semisimpleCharacterSet hp hf chars sigma' := by
  rcases hClassification with hEquivalent | ⟨t, hForward | hReverse⟩
  · exact semisimpleCharacterSet_eq_of_equivalent hp hf chars hEquivalent
  · rw [hForward.1, hForward.2]
    exact barsottiTate_semisimpleCharacterSet_eq_steinberg hp hf chars t
  · rw [hReverse.1, hReverse.2]
    exact (barsottiTate_semisimpleCharacterSet_eq_steinberg hp hf chars t).symm

namespace PhantomWeight

/-- A phantom weight with no zero coordinate is isolated under the
equivalence generated by invertible operations.  This is the observation used
for the Barsotti--Tate and Steinberg alternatives in the main theorem. -/
theorem eq_of_equivalent_of_all_coordinates_positive
    {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    {sigma tau : PhantomWeight p f}
    (hEquivalent : Equivalent hp hf sigma tau)
    (hPositive : ∀ i, 0 < sigma.u i) : sigma = tau := by
  let AllPositive : PhantomWeight p f → Prop := fun rho => ∀ i, 0 < rho.u i
  have hIsolated : ∀ {rho rho' : PhantomWeight p f},
      Equivalent hp hf rho rho' →
        (AllPositive rho → rho = rho') ∧ (AllPositive rho' → rho = rho') := by
    intro rho rho' h
    induction h with
    | rel rho rho' hStep =>
        constructor
        · intro hPos
          dsimp only [AllPositive] at hPos
          rcases hStep with
            ⟨j, valid, huj, hTarget⟩ | ⟨j, valid, huj1, hTarget⟩
          · rcases valid with ⟨huPositive, huNext⟩
            have := hPos (j + 1)
            omega
          · have := hPos j
            change rho.u j = 0 at valid
            omega
        · intro hPos
          dsimp only [AllPositive] at hPos
          rcases hStep with ⟨j, valid, huj, rfl⟩ | ⟨j, valid, huj1, rfl⟩
          · have hZero : (rho.mu hf j valid).u j = 0 := by
              simp [mu, huj]
            have := hPos j
            omega
          · have hZero : (rho.nu hp hf j valid).u (j + 1) = 0 := by
              have hsucc : j + 1 ≠ j := by
                intro h
                have hone : (1 : ZMod f) ≠ 0 := by
                  rw [Ne, ZMod.one_eq_zero_iff]
                  omega
                apply hone
                calc
                  (1 : ZMod f) = (j + 1) - j := by ring
                  _ = 0 := by rw [h]; simp
              simp [nu, hsucc, huj1]
            have := hPos (j + 1)
            omega
    | refl rho => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | symm rho rho' h ih =>
        exact ⟨fun hPos => (ih.2 hPos).symm, fun hPos => (ih.1 hPos).symm⟩
    | trans rho rho' rho'' h1 h2 ih1 ih2 =>
        constructor
        · intro hPos
          have hEq1 := ih1.1 hPos
          subst rho'
          exact ih2.1 hPos
        · intro hPos
          have hEq2 := ih2.2 hPos
          subst rho''
          exact ih1.2 hPos
  exact (hIsolated hEquivalent).1 hPositive

end PhantomWeight

/-- The six case-indexed conclusions of the manuscript's key theorem.  The
natural `length` in the negative-string constructor represents the terminal
index `j' = j + length` of case (N.a). -/
inductive KeyOutcome {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma') : Prop where
  | positive
      (hCarry : ∀ i, 0 < pin.pinnedNiveauOneCarry ∅ hEmpty i)
      (t : ZMod (p ^ f - 1))
      (hSource : sigma = PhantomWeight.unramified p f t)
      (hTarget : sigma' = PhantomWeight.critical p f t)

  | positiveBoundaryPositive
      (j : ZMod f)
      (hPrev : pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) ≤ 0)
      (hCurrent : 0 < pin.pinnedNiveauOneCarry ∅ hEmpty j)
      (huPositive : 0 < sigma.u j)
      (valid : sigma.MuValid j)
      (hSupport : semisimpleCharacterSet hp hf chars (sigma.mu hf j valid) ⊆
        semisimpleCharacterSet hp hf chars sigma')
  | positiveBoundaryZero
      (j : ZMod f)
      (hPrev : pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) ≤ 0)
      (hCurrent : 0 < pin.pinnedNiveauOneCarry ∅ hEmpty j)
      (huZero : sigma.u j = 0)
      (valid : sigma.ThetaValid j)
      (hSupport :
        semisimpleCharacterSet hp hf chars (sigma.theta hf j valid) ⊆
          semisimpleCharacterSet hp hf chars sigma')
  | negativeBoundaryReachesPositive
      (hAllNonpositive : ∀ i,
        pin.pinnedNiveauOneCarry ∅ hEmpty i ≤ 0)
      (j : ZMod f)
      (hPrev : pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) = 0)
      (hCurrent : pin.pinnedNiveauOneCarry ∅ hEmpty j < 0)
      (length : Nat)
      (hInterval : ∀ k : Nat, k ≤ length →
        pin.pinnedNiveauOneCarry ∅ hEmpty (j + (k : ZMod f)) < 0 ∧
          sigma.u (j + (k : ZMod f)) = 0)
      (hEndpointPositive :
        0 < sigma.u (j + ((length + 1 : Nat) : ZMod f)))
      (valid : sigma.NuValid (j + (length : ZMod f)))
      (hSupport : semisimpleCharacterSet hp hf chars
          (sigma.nu (by omega) hf (j + (length : ZMod f)) valid) ⊆
        semisimpleCharacterSet hp hf chars sigma')
  | negativeBoundaryNoPositive
      (hAllNonpositive : ∀ i,
        pin.pinnedNiveauOneCarry ∅ hEmpty i ≤ 0)
      (j : ZMod f)
      (hPrev : pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) = 0)
      (hCurrent : pin.pinnedNiveauOneCarry ∅ hEmpty j < 0)
      (hNoString : ¬ NegativeStringToPositive
        (pin.pinnedNiveauOneCarry ∅ hEmpty) sigma.u j)
      (valid : sigma.ThetaValid j)
      (hSupport :
        semisimpleCharacterSet hp hf chars (sigma.theta hf j valid) ⊆
          semisimpleCharacterSet hp hf chars sigma')
  | negative
      (hCarry : ∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i < 0)
      (t : ZMod (p ^ f - 1))
      (hSource : sigma = PhantomWeight.unramified p f t)
      (hTarget : sigma' = PhantomWeight.critical p f t)

/-- All six conditional conclusions in the key theorem, together with the
exhaustiveness assertion.  The boundary fields are universal because the
refined cases can hold at more than one index. -/
structure KeyConclusions {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma') : Prop where
  positive :
    (∀ i, 0 < pin.pinnedNiveauOneCarry ∅ hEmpty i) →
      ∃ t : ZMod (p ^ f - 1),
        sigma = PhantomWeight.unramified p f t ∧
          sigma' = PhantomWeight.critical p f t
  positiveBoundaryPositive : ∀ j : ZMod f,
    pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) ≤ 0 →
    0 < pin.pinnedNiveauOneCarry ∅ hEmpty j →
    0 < sigma.u j →
      ∃ valid : sigma.MuValid j,
        semisimpleCharacterSet hp hf chars (sigma.mu hf j valid) ⊆
          semisimpleCharacterSet hp hf chars sigma'
  positiveBoundaryZero : ∀ j : ZMod f,
    pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) ≤ 0 →
    0 < pin.pinnedNiveauOneCarry ∅ hEmpty j →
    sigma.u j = 0 →
      ∃ valid : sigma.ThetaValid j,
        semisimpleCharacterSet hp hf chars (sigma.theta hf j valid) ⊆
          semisimpleCharacterSet hp hf chars sigma'
  negativeBoundaryReachesPositive :
    (∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i ≤ 0) →
    ∀ (j : ZMod f),
    pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) = 0 →
    pin.pinnedNiveauOneCarry ∅ hEmpty j < 0 →
    ∀ length : Nat,
    (∀ k : Nat, k ≤ length →
      pin.pinnedNiveauOneCarry ∅ hEmpty (j + (k : ZMod f)) < 0 ∧
        sigma.u (j + (k : ZMod f)) = 0) →
    0 < sigma.u (j + ((length + 1 : Nat) : ZMod f)) →
      ∃ valid : sigma.NuValid (j + (length : ZMod f)),
        semisimpleCharacterSet hp hf chars
            (sigma.nu (by omega) hf (j + (length : ZMod f)) valid) ⊆
          semisimpleCharacterSet hp hf chars sigma'
  negativeBoundaryNoPositive :
    (∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i ≤ 0) →
    ∀ j : ZMod f,
    pin.pinnedNiveauOneCarry ∅ hEmpty (j - 1) = 0 →
    pin.pinnedNiveauOneCarry ∅ hEmpty j < 0 →
    ¬ NegativeStringToPositive
      (pin.pinnedNiveauOneCarry ∅ hEmpty) sigma.u j →
      ∃ valid : sigma.ThetaValid j,
        semisimpleCharacterSet hp hf chars (sigma.theta hf j valid) ⊆
          semisimpleCharacterSet hp hf chars sigma'
  negative :
    (∀ i, pin.pinnedNiveauOneCarry ∅ hEmpty i < 0) →
      ∃ t : ZMod (p ^ f - 1),
        sigma = PhantomWeight.unramified p f t ∧
          sigma' = PhantomWeight.critical p f t
  exhaustive : CarrySixCase (pin.pinnedNiveauOneCarry ∅ hEmpty) sigma.u

namespace Pinning

/-- A selected six-case outcome, retained as an auxiliary corollary of the
case analysis. -/
theorem key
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
    (hNotSpecial : ∀ t : ZMod (p ^ f - 1),
      ¬ ((sigma = PhantomWeight.barsottiTate p f (by omega) t ∧
            sigma' = PhantomWeight.steinberg p f t) ∨
          (sigma = PhantomWeight.steinberg p f t ∧
            sigma' = PhantomWeight.barsottiTate p f (by omega) t))) :
    KeyOutcome pin hEmpty := by
  have hPrelim := pin.preliminaries hp3 hsubset hEmpty hMinimal hNe
  have hCase := pin.pinnedEmptyCarry_sixCases hEmpty hNe
  cases hCase with
  | positive hCarry =>
      rcases hPrelim.1 hCarry with ⟨t, hPair | hSpecial⟩
      · exact .positive hCarry t hPair.1 hPair.2
      · exact False.elim (hNotSpecial t (Or.inl hSpecial))
  | positiveBoundaryPositive j hPrev hCurrent huPositive =>
      rcases hPrelim.2.1 j hPrev hCurrent with
        ⟨length, _hPositive, _hEnd, hZero⟩
      have huNext : sigma.u (j + 1) = 0 := by
        simpa using hZero 1 (by omega) (by omega)
      let valid : sigma.MuValid j := ⟨huPositive, huNext⟩
      have hSupport := pin.pa_mu_support_subset_of_minimalPositiveBoundary
        hp3 hpOdd hsubset hEmpty hMinimal hNe j hPrev hCurrent huPositive
      exact .positiveBoundaryPositive j hPrev hCurrent huPositive valid (by
        simpa only [valid] using hSupport)
  | positiveBoundaryZero j hPrev hCurrent huZero =>
      rcases hPrelim.2.1 j hPrev hCurrent with
        ⟨length, _hPositive, _hEnd, hZero⟩
      have huNext : sigma.u (j + 1) = 0 := by
        simpa using hZero 1 (by omega) (by omega)
      let valid : sigma.ThetaValid j := ⟨by omega, huNext⟩
      have hSupport := pin.pb_theta_support_subset_of_minimalPositiveBoundary
        hp3 hsubset hEmpty hMinimal hNe j hPrev hCurrent huZero
      exact .positiveBoundaryZero j hPrev hCurrent huZero valid (by
        simpa only [valid] using hSupport)
  | negativeBoundaryReachesPositive hAllNonpositive j hPrev hCurrent hString =>
      rcases hString with ⟨length, hInterval, hEndpointPositive⟩
      let start : ZMod f := j - 1
      have hIndex (k : Nat) :
          start + (k + 1 : Nat) = j + (k : ZMod f) := by
        dsimp only [start]
        push_cast
        ring
      have hOperationIndex : start + (length + 1 : Nat) =
          j + (length : ZMod f) := hIndex length
      have hEndpointIndex : start + (length + 2 : Nat) =
          j + (length + 1 : Nat) := by
        simpa only [Nat.add_assoc] using hIndex (length + 1)
      have hZero : sigma.u (j + (length : ZMod f)) = 0 :=
        (hInterval length (by omega)).2
      let valid : sigma.NuValid (j + (length : ZMod f)) := hZero
      have hEndpointCoord : j + (length : ZMod f) + 1 =
          j + (length + 1 : Nat) := by
        push_cast
        ring
      have hBaseNonzero : ∀ k, 1 ≤ k → k ≤ length + 1 →
          pin.pinnedNiveauOneCarry ∅ hEmpty
            (start + (k : ZMod f)) ≠ 0 := by
        intro k hkLower hkUpper
        let n := k - 1
        have hkEq : k = n + 1 := by
          dsimp only [n]
          omega
        have hnUpper : n ≤ length := by
          dsimp only [n]
          omega
        rw [hkEq, hIndex]
        exact ne_of_lt (hInterval n hnUpper).1
      have hValidNoninvertible :
          PhantomOperation.ValidNoninvertible .nu sigma
            (j + (length : ZMod f)) :=
        pin.negativeStringEnd_nu_validNoninvertible hEmpty hMinimal
          (j + (length : ZMod f)) hZero (hInterval length (by omega)).1
      have hEndpointStrict : sigma.u (j + (length + 1 : Nat)) < p := by
        have hUpper := sigma.u_le (j + (length + 1 : Nat))
        have hNotP : sigma.u (j + (length + 1 : Nat)) ≠ p := by
          intro hP
          apply hValidNoninvertible.2
          exact ⟨hZero, by simpa only [hEndpointCoord] using hP⟩
        omega
      have hEndpointPositive' :
          0 < sigma.u (j + ((length + 1 : Nat) : ZMod f)) := by
        simpa only [Nat.cast_add, Nat.cast_one] using hEndpointPositive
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
      exact .negativeBoundaryReachesPositive hAllNonpositive j hPrev hCurrent
        length hInterval hEndpointPositive' valid (by
          simpa only [valid, hOperationIndex] using hSupport)
  | negativeBoundaryNoPositive hAllNonpositive j hPrev hCurrent hNoString =>
      let valid : sigma.ThetaValid j :=
        pin.nbMinimalThetaValid hp3 hsubset hEmpty hMinimal hNe
          hAllNonpositive j hPrev hCurrent hNoString
      have hSupport :=
        pin.nb_theta_support_subset_of_minimalNegativeBoundaryNoPositive
          hp3 hpOdd hsubset hEmpty hMinimal hNe
          (.negativeBoundaryNoPositive hAllNonpositive j hPrev hCurrent
            hNoString) hAllNonpositive j hPrev hCurrent hNoString
      exact .negativeBoundaryNoPositive hAllNonpositive j hPrev hCurrent
        hNoString valid (by simpa only [valid] using hSupport)
  | negative hCarry =>
      rcases hPrelim.2.2.2 hCarry with ⟨t, hPair | hSpecial⟩
      · exact .negative hCarry t hPair.1 hPair.2
      · exact False.elim (hNotSpecial t (Or.inr hSpecial))

/-- The key theorem in its simultaneous form: every applicable refined case
has its operation-containment conclusion, and at least one case holds. -/
-- KLSposet.Pinning.key_all_cases formalizes \label{thm:key} in poset.tex.
theorem key_all_cases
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
    (hNotSpecial : ∀ t : ZMod (p ^ f - 1),
      ¬ ((sigma = PhantomWeight.barsottiTate p f (by omega) t ∧
            sigma' = PhantomWeight.steinberg p f t) ∨
          (sigma = PhantomWeight.steinberg p f t ∧
            sigma' = PhantomWeight.barsottiTate p f (by omega) t))) :
    KeyConclusions pin hEmpty := by
  have hPrelim := pin.preliminaries hp3 hsubset hEmpty hMinimal hNe
  refine
    { positive := ?_
      positiveBoundaryPositive := ?_
      positiveBoundaryZero := ?_
      negativeBoundaryReachesPositive := ?_
      negativeBoundaryNoPositive := ?_
      negative := ?_
      exhaustive := pin.pinnedEmptyCarry_sixCases hEmpty hNe }
  · intro hCarry
    rcases hPrelim.1 hCarry with ⟨t, hPair | hSpecial⟩
    · exact ⟨t, hPair⟩
    · exact False.elim (hNotSpecial t (Or.inl hSpecial))
  · intro j hPrev hCurrent huPositive
    rcases hPrelim.2.1 j hPrev hCurrent with
      ⟨length, _hPositive, _hEnd, hZero⟩
    have huNext : sigma.u (j + 1) = 0 := by
      simpa using hZero 1 (by omega) (by omega)
    let valid : sigma.MuValid j := ⟨huPositive, huNext⟩
    refine ⟨valid, ?_⟩
    have hSupport := pin.pa_mu_support_subset_of_minimalPositiveBoundary
      hp3 hpOdd hsubset hEmpty hMinimal hNe j hPrev hCurrent huPositive
    simpa only [valid] using hSupport
  · intro j hPrev hCurrent huZero
    rcases hPrelim.2.1 j hPrev hCurrent with
      ⟨length, _hPositive, _hEnd, hZero⟩
    have huNext : sigma.u (j + 1) = 0 := by
      simpa using hZero 1 (by omega) (by omega)
    let valid : sigma.ThetaValid j := ⟨by omega, huNext⟩
    refine ⟨valid, ?_⟩
    have hSupport := pin.pb_theta_support_subset_of_minimalPositiveBoundary
      hp3 hsubset hEmpty hMinimal hNe j hPrev hCurrent huZero
    simpa only [valid] using hSupport
  · intro hAllNonpositive j hPrev hCurrent length hInterval
      hEndpointPositive
    let start : ZMod f := j - 1
    have hIndex (k : Nat) :
        start + (k + 1 : Nat) = j + (k : ZMod f) := by
      dsimp only [start]
      push_cast
      ring
    have hOperationIndex : start + (length + 1 : Nat) =
        j + (length : ZMod f) := hIndex length
    have hEndpointIndex : start + (length + 2 : Nat) =
        j + (length + 1 : Nat) := by
      simpa only [Nat.add_assoc] using hIndex (length + 1)
    have hZero : sigma.u (j + (length : ZMod f)) = 0 :=
      (hInterval length (by omega)).2
    let valid : sigma.NuValid (j + (length : ZMod f)) := hZero
    have hEndpointCoord : j + (length : ZMod f) + 1 =
        j + (length + 1 : Nat) := by
      push_cast
      ring
    have hBaseNonzero : ∀ k, 1 ≤ k → k ≤ length + 1 →
        pin.pinnedNiveauOneCarry ∅ hEmpty
          (start + (k : ZMod f)) ≠ 0 := by
      intro k hkLower hkUpper
      let n := k - 1
      have hkEq : k = n + 1 := by
        dsimp only [n]
        omega
      have hnUpper : n ≤ length := by
        dsimp only [n]
        omega
      rw [hkEq, hIndex]
      exact ne_of_lt (hInterval n hnUpper).1
    have hValidNoninvertible :
        PhantomOperation.ValidNoninvertible .nu sigma
          (j + (length : ZMod f)) :=
      pin.negativeStringEnd_nu_validNoninvertible hEmpty hMinimal
        (j + (length : ZMod f)) hZero (hInterval length (by omega)).1
    have hEndpointStrict : sigma.u (j + (length + 1 : Nat)) < p := by
      have hUpper := sigma.u_le (j + (length + 1 : Nat))
      have hNotP : sigma.u (j + (length + 1 : Nat)) ≠ p := by
        intro hP
        apply hValidNoninvertible.2
        exact ⟨hZero, by simpa only [hEndpointCoord] using hP⟩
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
    refine ⟨valid, ?_⟩
    simpa only [valid, hOperationIndex] using hSupport
  · intro hAllNonpositive j hPrev hCurrent hNoString
    let valid : sigma.ThetaValid j :=
      pin.nbMinimalThetaValid hp3 hsubset hEmpty hMinimal hNe
        hAllNonpositive j hPrev hCurrent hNoString
    refine ⟨valid, ?_⟩
    have hSupport :=
      pin.nb_theta_support_subset_of_minimalNegativeBoundaryNoPositive
        hp3 hpOdd hsubset hEmpty hMinimal hNe
        (.negativeBoundaryNoPositive hAllNonpositive j hPrev hCurrent
          hNoString) hAllNonpositive j hPrev hCurrent hNoString
    simpa only [valid] using hSupport
  · intro hCarry
    rcases hPrelim.2.2.2 hCarry with ⟨t, hPair | hSpecial⟩
    · exact ⟨t, hPair⟩
    · exact False.elim (hNotSpecial t (Or.inr hSpecial))

/-- For an equality equipped with a minimal pinning, the key theorem and the
strictness of every one of its six conclusions leave only literal equality or
the exceptional Barsotti--Tate/Steinberg pair. -/
theorem eq_or_barsottiTate_steinberg_of_semisimpleCharacterSet_eq
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f}
    (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hpOdd : Odd p)
    (hEq : semisimpleCharacterSet hp hf chars sigma =
      semisimpleCharacterSet hp hf chars sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hMinimal : pin.IsMinimal hEmpty) :
    sigma = sigma' ∨
      ∃ t : ZMod (p ^ f - 1),
        (sigma = PhantomWeight.barsottiTate p f (by omega) t ∧
            sigma' = PhantomWeight.steinberg p f t) ∨
          (sigma = PhantomWeight.steinberg p f t ∧
            sigma' = PhantomWeight.barsottiTate p f (by omega) t) := by
  by_cases hNe : sigma = sigma'
  · exact Or.inl hNe
  right
  by_cases hSpecial : ∃ t : ZMod (p ^ f - 1),
      (sigma = PhantomWeight.barsottiTate p f (by omega) t ∧
          sigma' = PhantomWeight.steinberg p f t) ∨
        (sigma = PhantomWeight.steinberg p f t ∧
          sigma' = PhantomWeight.barsottiTate p f (by omega) t)
  · exact hSpecial
  have hSubset : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma' := by
    rw [hEq]
  have hNotSpecial (t : ZMod (p ^ f - 1)) :
      ¬ ((sigma = PhantomWeight.barsottiTate p f (by omega) t ∧
            sigma' = PhantomWeight.steinberg p f t) ∨
          (sigma = PhantomWeight.steinberg p f t ∧
            sigma' = PhantomWeight.barsottiTate p f (by omega) t)) := by
    intro ht
    exact hSpecial ⟨t, ht⟩
  have hOutcome := pin.key hp3 hpOdd hSubset hEmpty hMinimal hNe hNotSpecial
  cases hOutcome with
  | positive hCarry t hSource hTarget =>
      exfalso
      have hStrict := unramified_semisimpleCharacterSet_ssubset_critical
        hp3 hf chars t
      have hBack : semisimpleCharacterSet hp hf chars
          (PhantomWeight.critical p f t) ⊆
        semisimpleCharacterSet hp hf chars
          (PhantomWeight.unramified p f t) := by
        rw [← hTarget, ← hSource, hEq]
      exact (Set.ssubset_iff_subset_ne.mp hStrict).2
        (Set.Subset.antisymm hStrict.1 hBack)
  | positiveBoundaryPositive j hPrev hCurrent huPositive valid hSupport =>
      exfalso
      have hValidNoninvertible :=
        pin.positiveBoundaryPositive_mu_validNoninvertible hEmpty hMinimal j
          huPositive valid.2 hCurrent
      have hNoninvertible : sigma.u j ≠ 1 := by
        intro hOne
        exact hValidNoninvertible.2 ⟨hOne, valid.2⟩
      have hStrict := mu_semisimpleCharacterSet_ssubset hp3 hf chars sigma j
        valid hNoninvertible
      have hBack : semisimpleCharacterSet hp hf chars (sigma.mu hf j valid) ⊆
          semisimpleCharacterSet hp hf chars sigma := by
        simpa only [hEq] using hSupport
      exact (Set.ssubset_iff_subset_ne.mp hStrict).2
        (Set.Subset.antisymm hStrict.1 hBack)
  | positiveBoundaryZero j hPrev hCurrent huZero valid hSupport =>
      exfalso
      have hStrict := theta_semisimpleCharacterSet_ssubset hp3 hf chars sigma j
        valid
      have hBack : semisimpleCharacterSet hp hf chars (sigma.theta hf j valid) ⊆
          semisimpleCharacterSet hp hf chars sigma := by
        simpa only [hEq] using hSupport
      exact (Set.ssubset_iff_subset_ne.mp hStrict).2
        (Set.Subset.antisymm hStrict.1 hBack)
  | negativeBoundaryReachesPositive hAllNonpositive j hPrev hCurrent length
      hInterval hEndpointPositive valid hSupport =>
      exfalso
      have hCurrentAtEnd : pin.pinnedNiveauOneCarry ∅ hEmpty
          (j + (length : ZMod f)) < 0 := (hInterval length (by omega)).1
      have hValidNoninvertible := pin.negativeStringEnd_nu_validNoninvertible
        hEmpty hMinimal (j + (length : ZMod f)) valid hCurrentAtEnd
      have hNoninvertible : sigma.u (j + (length : ZMod f) + 1) ≠ p := by
        intro hP
        exact hValidNoninvertible.2 ⟨valid, hP⟩
      have hStrict := nu_semisimpleCharacterSet_ssubset hp3 hf chars sigma
        (j + (length : ZMod f)) valid hNoninvertible
      have hBack : semisimpleCharacterSet hp hf chars
          (sigma.nu (by omega) hf (j + (length : ZMod f)) valid) ⊆
          semisimpleCharacterSet hp hf chars sigma := by
        simpa only [hEq] using hSupport
      exact (Set.ssubset_iff_subset_ne.mp hStrict).2
        (Set.Subset.antisymm hStrict.1 hBack)
  | negativeBoundaryNoPositive hAllNonpositive j hPrev hCurrent hNoString valid
      hSupport =>
      exfalso
      have hStrict := theta_semisimpleCharacterSet_ssubset hp3 hf chars sigma j
        valid
      have hBack : semisimpleCharacterSet hp hf chars (sigma.theta hf j valid) ⊆
          semisimpleCharacterSet hp hf chars sigma := by
        simpa only [hEq] using hSupport
      exact (Set.ssubset_iff_subset_ne.mp hStrict).2
        (Set.Subset.antisymm hStrict.1 hBack)
  | negative hCarry t hSource hTarget =>
      exfalso
      have hStrict := unramified_semisimpleCharacterSet_ssubset_critical
        hp3 hf chars t
      have hBack : semisimpleCharacterSet hp hf chars
          (PhantomWeight.critical p f t) ⊆
        semisimpleCharacterSet hp hf chars
          (PhantomWeight.unramified p f t) := by
        rw [← hTarget, ← hSource, hEq]
      exact (Set.ssubset_iff_subset_ne.mp hStrict).2
        (Set.Subset.antisymm hStrict.1 hBack)

end Pinning

/-- Part (i) of the main theorem: equality of semisimple character sets is
equivalent to phantom-weight equivalence, with exactly the stated
Barsotti--Tate/Steinberg exception. -/
-- KLSposet.semisimpleCharacterSet_eq_iff_equivalent_or_barsottiTate_steinberg formalizes \label{thm:Zss-in-phantom} in poset.tex.
theorem semisimpleCharacterSet_eq_iff_equivalent_or_barsottiTate_steinberg
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp3 : 3 ≤ p) (hpOdd : Odd p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f) :
    semisimpleCharacterSet (by omega) hf chars sigma =
        semisimpleCharacterSet (by omega) hf chars sigma' ↔
      PhantomWeight.Equivalent (by omega) hf sigma sigma' ∨
        ∃ t : ZMod (p ^ f - 1),
          (sigma = PhantomWeight.barsottiTate p f (by omega) t ∧
              sigma' = PhantomWeight.steinberg p f t) ∨
            (sigma = PhantomWeight.steinberg p f t ∧
              sigma' = PhantomWeight.barsottiTate p f (by omega) t) := by
  constructor
  · intro hEq
    have hSubset : semisimpleCharacterSet (by omega) hf chars sigma ⊆
        semisimpleCharacterSet (by omega) hf chars sigma' := by
      rw [hEq]
    let pin : Pinning (by omega) hf chars sigma sigma' :=
      canonicalPinning (by omega) hf chars sigma sigma'
    have hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
        compatibleProfiles (by omega) hf chars sigma sigma' :=
      niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
        hSubset ∅
    rcases pin.exists_isMinimal_after_equivalent hEmpty with
      ⟨tau, hTauSigma, minimalPin, hMinimalEmpty, hMinimal⟩
    have hTauSupport : semisimpleCharacterSet (by omega) hf chars tau =
        semisimpleCharacterSet (by omega) hf chars sigma :=
      semisimpleCharacterSet_eq_of_equivalent (by omega) hf chars hTauSigma
    have hTauTarget : semisimpleCharacterSet (by omega) hf chars tau =
        semisimpleCharacterSet (by omega) hf chars sigma' :=
      hTauSupport.trans hEq
    rcases minimalPin.eq_or_barsottiTate_steinberg_of_semisimpleCharacterSet_eq
        hp3 hpOdd hTauTarget hMinimalEmpty hMinimal with
      hLiteral | ⟨t, hForward | hReverse⟩
    · left
      have hSigmaTau :=
        (PhantomWeight.equivalent_isEquivalence (by omega) hf).symm hTauSigma
      simpa only [hLiteral] using hSigmaTau
    · right
      have hPositive : ∀ i, 0 < tau.u i := by
        intro i
        rw [hForward.1]
        simp [PhantomWeight.barsottiTate, PhantomWeight.constantWeight]
      have hTauEqSigma :=
        PhantomWeight.eq_of_equivalent_of_all_coordinates_positive
          (by omega) hf hTauSigma hPositive
      exact ⟨t, Or.inl ⟨hTauEqSigma.symm.trans hForward.1, hForward.2⟩⟩
    · right
      have hPositive : ∀ i, 0 < tau.u i := by
        intro i
        rw [hReverse.1]
        simp [PhantomWeight.steinberg, PhantomWeight.constantWeight]
        omega
      have hTauEqSigma :=
        PhantomWeight.eq_of_equivalent_of_all_coordinates_positive
          (by omega) hf hTauSigma hPositive
      exact ⟨t, Or.inr ⟨hTauEqSigma.symm.trans hReverse.1, hReverse.2⟩⟩
  · exact semisimpleCharacterSet_eq_of_equivalent_or_barsottiTate_steinberg
      (by omega) hf chars

/-- The four alternatives in part (ii) of the main theorem, retaining the
source phantom weight, operation index, and validity proof in the three local
operation cases. -/
-- KLSposet.SimpleSupportInclusionClassification formalizes \label{thm:Zss-in-phantom} in poset.tex.
inductive SimpleSupportInclusionClassification
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (X Y : Set (OrderedCharacterPair I A)) : Prop where
  | mu (sigma : PhantomWeight p f) (j : ZMod f)
      (valid : sigma.MuValid j)
      (hSource : X = semisimpleCharacterSet hp hf chars sigma)
      (hTarget : Y = semisimpleCharacterSet hp hf chars (sigma.mu hf j valid))
  | theta (sigma : PhantomWeight p f) (j : ZMod f)
      (valid : sigma.ThetaValid j)
      (hSource : X = semisimpleCharacterSet hp hf chars sigma)
      (hTarget : Y = semisimpleCharacterSet hp hf chars (sigma.theta hf j valid))
  | nu (sigma : PhantomWeight p f) (j : ZMod f)
      (valid : sigma.NuValid j)
      (hSource : X = semisimpleCharacterSet hp hf chars sigma)
      (hTarget : Y = semisimpleCharacterSet hp hf chars
        (sigma.nu (by omega) hf j valid))
  | unramifiedCritical (t : ZMod (p ^ f - 1))
      (hSource : X = semisimpleCharacterSet hp hf chars
        (PhantomWeight.unramified p f t))
      (hTarget : Y = semisimpleCharacterSet hp hf chars
        (PhantomWeight.critical p f t))

/-- Part (ii) of the main theorem: every simple proper inclusion in the
family of semisimple character sets is induced by one valid local operation,
or is the unramified-to-critical inclusion with a common determinant
exponent. -/
-- KLSposet.simpleSupportInclusion_classification formalizes \label{thm:Zss-in-phantom} in poset.tex.
theorem simpleSupportInclusion_classification
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp3 : 3 ≤ p) (hpOdd : Odd p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (X Y : Set (OrderedCharacterPair I A))
    (hX : X ∈ semisimpleCharacterSetFamily (by omega) hf chars)
    (hY : Y ∈ semisimpleCharacterSetFamily (by omega) hf chars)
    (hSimple : SimpleInclusionIn
      (semisimpleCharacterSetFamily (by omega) hf chars) X Y) :
    SimpleSupportInclusionClassification (by omega) hf chars X Y := by
  rcases hX with ⟨sigma, rfl⟩
  rcases hY with ⟨sigma', rfl⟩
  have hSubset : semisimpleCharacterSet (by omega) hf chars sigma ⊆
      semisimpleCharacterSet (by omega) hf chars sigma' := hSimple.1.1
  have hSetsNe : semisimpleCharacterSet (by omega) hf chars sigma ≠
      semisimpleCharacterSet (by omega) hf chars sigma' := hSimple.1.ne
  let pin : Pinning (by omega) hf chars sigma sigma' :=
    canonicalPinning (by omega) hf chars sigma sigma'
  have hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles (by omega) hf chars sigma sigma' :=
    niveauOne_mem_compatibleProfiles_of_subset hp3 hf chars sigma sigma'
      hSubset ∅
  rcases pin.exists_isMinimal_after_equivalent hEmpty with
    ⟨tau, hTauSigma, minimalPin, hMinimalEmpty, hMinimal⟩
  have hTauSupport : semisimpleCharacterSet (by omega) hf chars tau =
      semisimpleCharacterSet (by omega) hf chars sigma :=
    semisimpleCharacterSet_eq_of_equivalent (by omega) hf chars hTauSigma
  have hTauSubset : semisimpleCharacterSet (by omega) hf chars tau ⊆
      semisimpleCharacterSet (by omega) hf chars sigma' := by
    rw [hTauSupport]
    exact hSubset
  have hTauNe : tau ≠ sigma' := by
    intro hEq
    subst tau
    exact hSetsNe hTauSupport.symm
  have hNotSpecial (t : ZMod (p ^ f - 1)) :
      ¬ ((tau = PhantomWeight.barsottiTate p f (by omega) t ∧
            sigma' = PhantomWeight.steinberg p f t) ∨
          (tau = PhantomWeight.steinberg p f t ∧
            sigma' = PhantomWeight.barsottiTate p f (by omega) t)) := by
    intro hSpecial
    have hTauTarget : semisimpleCharacterSet (by omega) hf chars tau =
        semisimpleCharacterSet (by omega) hf chars sigma' := by
      rcases hSpecial with hForward | hReverse
      · rw [hForward.1, hForward.2]
        exact barsottiTate_semisimpleCharacterSet_eq_steinberg
          (by omega) hf chars t
      · rw [hReverse.1, hReverse.2]
        exact (barsottiTate_semisimpleCharacterSet_eq_steinberg
          (by omega) hf chars t).symm
    exact hSetsNe (hTauSupport.symm.trans hTauTarget)
  have hIntermediate_eq_target
      (rho : PhantomWeight p f)
      (hLower : semisimpleCharacterSet (by omega) hf chars tau ⊂
        semisimpleCharacterSet (by omega) hf chars rho)
      (hUpper : semisimpleCharacterSet (by omega) hf chars rho ⊆
        semisimpleCharacterSet (by omega) hf chars sigma') :
      semisimpleCharacterSet (by omega) hf chars rho =
        semisimpleCharacterSet (by omega) hf chars sigma' := by
    by_contra hNe
    have hLower' : semisimpleCharacterSet (by omega) hf chars sigma ⊂
        semisimpleCharacterSet (by omega) hf chars rho := by
      simpa only [hTauSupport] using hLower
    have hUpper' : semisimpleCharacterSet (by omega) hf chars rho ⊂
        semisimpleCharacterSet (by omega) hf chars sigma' :=
      (Set.ssubset_iff_subset_ne).2 ⟨hUpper, hNe⟩
    exact hSimple.2 (semisimpleCharacterSet (by omega) hf chars rho)
      ⟨rho, rfl⟩ ⟨hLower', hUpper'⟩
  have hOutcome := minimalPin.key hp3 hpOdd hTauSubset hMinimalEmpty hMinimal
    hTauNe hNotSpecial
  cases hOutcome with
  | positive hCarry t hSource hTarget =>
      exact .unramifiedCritical t
        (hTauSupport.symm.trans (congrArg
          (semisimpleCharacterSet (by omega) hf chars) hSource))
        (congrArg (semisimpleCharacterSet (by omega) hf chars) hTarget)
  | positiveBoundaryPositive j hPrev hCurrent huPositive valid hSupport =>
      have hValidNoninvertible :=
        minimalPin.positiveBoundaryPositive_mu_validNoninvertible
          hMinimalEmpty hMinimal j huPositive valid.2 hCurrent
      have hStrict := mu_semisimpleCharacterSet_ssubset hp3 hf chars tau j
        valid (by
          intro hOne
          exact hValidNoninvertible.2 ⟨hOne, valid.2⟩)
      exact .mu tau j valid hTauSupport.symm
        (hIntermediate_eq_target (tau.mu hf j valid) hStrict hSupport).symm
  | positiveBoundaryZero j hPrev hCurrent huZero valid hSupport =>
      have hStrict := theta_semisimpleCharacterSet_ssubset hp3 hf chars tau j
        valid
      exact .theta tau j valid hTauSupport.symm
        (hIntermediate_eq_target (tau.theta hf j valid) hStrict hSupport).symm
  | negativeBoundaryReachesPositive hAllNonpositive j hPrev hCurrent length
      hInterval hEndpointPositive valid hSupport =>
      have hCurrentAtEnd : minimalPin.pinnedNiveauOneCarry ∅ hMinimalEmpty
          (j + (length : ZMod f)) < 0 := (hInterval length (by omega)).1
      have hValidNoninvertible :=
        minimalPin.negativeStringEnd_nu_validNoninvertible hMinimalEmpty hMinimal
          (j + (length : ZMod f)) valid hCurrentAtEnd
      have hStrict := nu_semisimpleCharacterSet_ssubset hp3 hf chars tau
        (j + (length : ZMod f)) valid (by
          intro hP
          exact hValidNoninvertible.2 ⟨valid, hP⟩)
      exact .nu tau (j + (length : ZMod f)) valid hTauSupport.symm
        (hIntermediate_eq_target
          (tau.nu (by omega) hf (j + (length : ZMod f)) valid)
          hStrict hSupport).symm
  | negativeBoundaryNoPositive hAllNonpositive j hPrev hCurrent hNoString valid
      hSupport =>
      have hStrict := theta_semisimpleCharacterSet_ssubset hp3 hf chars tau j
        valid
      exact .theta tau j valid hTauSupport.symm
        (hIntermediate_eq_target (tau.theta hf j valid) hStrict hSupport).symm
  | negative hCarry t hSource hTarget =>
      exact .unramifiedCritical t
        (hTauSupport.symm.trans (congrArg
          (semisimpleCharacterSet (by omega) hf chars) hSource))
        (congrArg (semisimpleCharacterSet (by omega) hf chars) hTarget)

namespace PhantomWeight

/-- The number of zero coordinates of a phantom weight. -/
def zeroCount {p f : Nat} (hf : 2 ≤ f) (sigma : PhantomWeight p f) : Nat := by
  letI : NeZero f := ⟨by omega⟩
  exact ∑ i : ZMod f, if sigma.u i = 0 then 1 else 0

/-- Applying a valid `mu_j` exchanges the source zero at `j+1` for a
possible target zero at `j`. This is the exact zero-count identity before
separating the invertible and non-invertible cases. -/
theorem zeroCount_mu {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (j : ZMod f) (valid : sigma.MuValid j) :
    sigma.zeroCount hf + (if sigma.u j = 1 then 1 else 0) =
      (sigma.mu hf j valid).zeroCount hf + 1 := by
  letI : NeZero f := ⟨by omega⟩
  classical
  have hsucc : j + 1 ≠ j := by
    intro h
    have hone : (1 : ZMod f) ≠ 0 := by
      rw [Ne, ZMod.one_eq_zero_iff]
      omega
    apply hone
    calc
      (1 : ZMod f) = (j + 1) - j := by ring
      _ = 0 := by rw [h]; simp
  have hpoint : ∀ i : ZMod f,
      (if sigma.u i = 0 then 1 else 0) +
          (if i = j then if sigma.u j = 1 then 1 else 0 else 0) =
        (if (sigma.mu hf j valid).u i = 0 then 1 else 0) +
          (if i = j + 1 then 1 else 0) := by
    intro i
    by_cases hij : i = j
    · subst i
      have huZero : sigma.u j ≠ 0 := Nat.ne_of_gt valid.1
      by_cases huOne : sigma.u j = 1
      · simp [mu, hsucc.symm, huOne]
      · have huSub : sigma.u j - 1 ≠ 0 := by omega
        simp [mu, hsucc.symm, huZero, huOne, huSub]
    · by_cases hij1 : i = j + 1
      · subst i
        have hpZero : p ≠ 0 := by omega
        simp [mu, hsucc, valid.2, hpZero]
      · simp [mu, hij, hij1]
  have hsum :
      (∑ i : ZMod f,
        ((if sigma.u i = 0 then 1 else 0) +
          (if i = j then if sigma.u j = 1 then 1 else 0 else 0))) =
        ∑ i : ZMod f, (
          (if (sigma.mu hf j valid).u i = 0 then 1 else 0) +
            (if i = j + 1 then 1 else 0)) :=
    Finset.sum_congr rfl (fun i _hi ↦ hpoint i)
  change ((∑ i : ZMod f, if sigma.u i = 0 then 1 else 0) +
      (if sigma.u j = 1 then 1 else 0)) =
    (∑ i : ZMod f, if (sigma.mu hf j valid).u i = 0 then 1 else 0) + 1
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] using hsum

/-- A valid non-invertible `mu_j` decreases the zero-coordinate count by
exactly one. -/
theorem zeroCount_mu_of_noninvertible {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (j : ZMod f) (valid : sigma.MuValid j)
    (hNoninvertible : sigma.u j ≠ 1) :
    sigma.zeroCount hf = (sigma.mu hf j valid).zeroCount hf + 1 := by
  simpa only [if_neg hNoninvertible, add_zero] using
    sigma.zeroCount_mu hp hf j valid

/-- An invertible `mu_j` preserves the zero-coordinate count. -/
theorem zeroCount_mu_of_invertible {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (j : ZMod f) (valid : sigma.MuValid j)
    (hInvertible : sigma.u j = 1) :
    sigma.zeroCount hf = (sigma.mu hf j valid).zeroCount hf := by
  have hCount := sigma.zeroCount_mu hp hf j valid
  rw [if_pos hInvertible] at hCount
  omega

/-- Applying a valid `theta_j` removes the successor zero and also removes
the current zero exactly when that current coordinate vanishes. -/
theorem zeroCount_theta {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (j : ZMod f) (valid : sigma.ThetaValid j) :
    sigma.zeroCount hf = (sigma.theta hf j valid).zeroCount hf + 1 +
      (if sigma.u j = 0 then 1 else 0) := by
  letI : NeZero f := ⟨by omega⟩
  classical
  have hsucc : j + 1 ≠ j := by
    intro h
    have hone : (1 : ZMod f) ≠ 0 := by
      rw [Ne, ZMod.one_eq_zero_iff]
      omega
    apply hone
    calc
      (1 : ZMod f) = (j + 1) - j := by ring
      _ = 0 := by rw [h]; simp
  have hpoint : ∀ i : ZMod f,
      (if sigma.u i = 0 then 1 else 0) =
        (if (sigma.theta hf j valid).u i = 0 then 1 else 0) +
          (if i = j + 1 then 1 else 0) +
            (if i = j then if sigma.u j = 0 then 1 else 0 else 0) := by
    intro i
    by_cases hij : i = j
    · subst i
      by_cases huZero : sigma.u j = 0
      · simp [theta, hsucc.symm, huZero]
      · simp [theta, hsucc.symm, huZero]
    · by_cases hij1 : i = j + 1
      · subst i
        have hpZero : p ≠ 0 := by omega
        simp [theta, hsucc, valid.2, hpZero]
      · simp [theta, hij, hij1]
  have hsum :
      (∑ i : ZMod f, if sigma.u i = 0 then 1 else 0) =
        ∑ i : ZMod f, (
          (if (sigma.theta hf j valid).u i = 0 then 1 else 0) +
            (if i = j + 1 then 1 else 0) +
              (if i = j then if sigma.u j = 0 then 1 else 0 else 0)) :=
    Finset.sum_congr rfl (fun i _hi ↦ hpoint i)
  change (∑ i : ZMod f, if sigma.u i = 0 then 1 else 0) =
    (∑ i : ZMod f, if (sigma.theta hf j valid).u i = 0 then 1 else 0) +
      1 + (if sigma.u j = 0 then 1 else 0)
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] using hsum

/-- Applying a valid `nu_j` removes the current zero. In the non-invertible
case it also removes a successor zero exactly when that coordinate vanishes. -/
theorem zeroCount_nu_of_noninvertible {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (j : ZMod f) (valid : sigma.NuValid j)
    (hNoninvertible : sigma.u (j + 1) ≠ p) :
    sigma.zeroCount hf =
      (sigma.nu hp hf j valid).zeroCount hf + 1 +
        (if sigma.u (j + 1) = 0 then 1 else 0) := by
  letI : NeZero f := ⟨by omega⟩
  classical
  have hsucc : j + 1 ≠ j := by
    intro h
    have hone : (1 : ZMod f) ≠ 0 := by
      rw [Ne, ZMod.one_eq_zero_iff]
      omega
    apply hone
    calc
      (1 : ZMod f) = (j + 1) - j := by ring
      _ = 0 := by rw [h]; simp
  have huSuccLt : sigma.u (j + 1) < p := by
    have huSuccLe := sigma.u_le (j + 1)
    omega
  have hpoint : ∀ i : ZMod f,
      (if sigma.u i = 0 then 1 else 0) =
        (if (sigma.nu hp hf j valid).u i = 0 then 1 else 0) +
          (if i = j then 1 else 0) +
            (if i = j + 1 then
              if sigma.u (j + 1) = 0 then 1 else 0 else 0) := by
    intro i
    by_cases hij : i = j
    · subst i
      have huZero : sigma.u j = 0 := valid
      simp [nu, huZero, hsucc.symm]
    · by_cases hij1 : i = j + 1
      · subst i
        have hTargetPositive : p - sigma.u (j + 1) ≠ 0 := by omega
        have hpZero : p ≠ 0 := by omega
        by_cases huZero : sigma.u (j + 1) = 0
        · simp [nu, hsucc, huZero, hpZero]
        · simp [nu, hsucc, huZero, hTargetPositive]
      · simp [nu, hij, hij1]
  have hsum :
      (∑ i : ZMod f, if sigma.u i = 0 then 1 else 0) =
        ∑ i : ZMod f, (
          (if (sigma.nu hp hf j valid).u i = 0 then 1 else 0) +
            (if i = j then 1 else 0) +
              (if i = j + 1 then
                if sigma.u (j + 1) = 0 then 1 else 0 else 0)) :=
    Finset.sum_congr rfl (fun i _hi ↦ hpoint i)
  change (∑ i : ZMod f, if sigma.u i = 0 then 1 else 0) =
    (∑ i : ZMod f, if (sigma.nu hp hf j valid).u i = 0 then 1 else 0) +
      1 + (if sigma.u (j + 1) = 0 then 1 else 0)
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] using hsum

/-- An invertible `nu_j` preserves the zero-coordinate count. -/
theorem zeroCount_nu_of_invertible {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (j : ZMod f) (valid : sigma.NuValid j)
    (hInvertible : sigma.u (j + 1) = p) :
    sigma.zeroCount hf = (sigma.nu hp hf j valid).zeroCount hf := by
  rcases sigma.mu_nu_inverse hp hf j valid hInvertible with
    ⟨validNu, validMu, hInverse⟩
  have hValidEq : validNu = valid := Subsingleton.elim _ _
  cases hValidEq
  have huZero : sigma.u j = 0 := valid
  have hTargetOne : (sigma.nu hp hf j valid).u j = 1 := by
    simp [nu, huZero]
  have hCount := (sigma.nu hp hf j valid).zeroCount_mu_of_invertible
    hp hf j validMu hTargetOne
  rw [hInverse] at hCount
  exact hCount.symm

/-- The zero-coordinate count is invariant under the equivalence generated
by invertible local operations. -/
theorem zeroCount_eq_of_equivalent {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    {sigma tau : PhantomWeight p f} (hEquivalent : Equivalent hp hf sigma tau) :
    sigma.zeroCount hf = tau.zeroCount hf := by
  induction hEquivalent with
  | rel sigma tau hStep =>
      rcases hStep with ⟨j, valid, huj, rfl⟩ | ⟨j, valid, huj1, rfl⟩
      · exact sigma.zeroCount_mu_of_invertible hp hf j valid huj
      · exact sigma.zeroCount_nu_of_invertible hp hf j valid huj1
  | refl sigma => rfl
  | symm sigma tau _ ih => exact ih.symm
  | trans sigma tau upsilon _ _ ihSigmaTau ihTauUpsilon =>
      exact ihSigmaTau.trans ihTauUpsilon

end PhantomWeight

/-- Equality of semisimple support sets forces equality of the number of zero
coordinates of their phantom-weight representatives. This is the
well-definedness argument for the invariant `c` in Instruction 0002. -/
theorem zeroCount_eq_of_semisimpleCharacterSet_eq
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp3 : 3 ≤ p) (hpOdd : Odd p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma tau : PhantomWeight p f)
    (hEq : semisimpleCharacterSet (by omega) hf chars sigma =
      semisimpleCharacterSet (by omega) hf chars tau) :
    sigma.zeroCount hf = tau.zeroCount hf := by
  rcases (semisimpleCharacterSet_eq_iff_equivalent_or_barsottiTate_steinberg
      hp3 hpOdd hf chars sigma tau).mp hEq with
    hEquivalent | ⟨t, hForward | hReverse⟩
  · exact PhantomWeight.zeroCount_eq_of_equivalent (by omega) hf hEquivalent
  · rw [hForward.1, hForward.2]
    have hpZero : p ≠ 0 := by omega
    simp [PhantomWeight.zeroCount, PhantomWeight.barsottiTate,
      PhantomWeight.steinberg, PhantomWeight.constantWeight, hpZero]
  · rw [hReverse.1, hReverse.2]
    have hpZero : p ≠ 0 := by omega
    simp [PhantomWeight.zeroCount, PhantomWeight.barsottiTate,
      PhantomWeight.steinberg, PhantomWeight.constantWeight, hpZero]

/-- A member of the finite family `rZss` of semisimple support sets. -/
def SemisimpleSupportSet
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A) :=
  {X : Set (OrderedCharacterPair I A) //
    X ∈ semisimpleCharacterSetFamily hp hf chars}

/-- The inclusion order on members of the semisimple support family. -/
instance semisimpleSupportSetPartialOrder
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f}
    {chars : FundamentalCharacterSystem p f I A} :
    PartialOrder (SemisimpleSupportSet hp hf chars) :=
  PartialOrder.lift Subtype.val Subtype.val_injective

/-- A chosen phantom-weight representative of a member of `rZss`. -/
noncomputable def semisimpleSupportRepresentative
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f}
    {chars : FundamentalCharacterSystem p f I A}
    (Y : SemisimpleSupportSet hp hf chars) : PhantomWeight p f :=
  Classical.choose Y.property

/-- The chosen representative realizes the given member of `rZss`. -/
theorem semisimpleSupportRepresentative_spec
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f}
    {chars : FundamentalCharacterSystem p f I A}
    (Y : SemisimpleSupportSet hp hf chars) :
    semisimpleCharacterSet hp hf chars (semisimpleSupportRepresentative Y) =
      Y.1 :=
  Classical.choose_spec Y.property

/-- The invariant `c(Y)`: the number of zero coordinates of any
phantom-weight representative of the semisimple support set `Y`. -/
noncomputable def semisimpleSupportZeroCount
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f}
    {chars : FundamentalCharacterSystem p f I A}
    (Y : SemisimpleSupportSet hp hf chars) : Nat :=
  (semisimpleSupportRepresentative Y).zeroCount hf

/-- The support-set invariant `c` equals the zero count of every chosen or
presented phantom-weight representative, not only its defining choice. -/
theorem semisimpleSupportZeroCount_eq
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp3 : 3 ≤ p) (hpOdd : Odd p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (Y : SemisimpleSupportSet (by omega) hf chars)
    (sigma : PhantomWeight p f)
    (hSigma : Y.1 = semisimpleCharacterSet (by omega) hf chars sigma) :
    semisimpleSupportZeroCount Y = sigma.zeroCount hf := by
  apply zeroCount_eq_of_semisimpleCharacterSet_eq hp3 hpOdd hf chars
  exact (semisimpleSupportRepresentative_spec Y).trans hSigma

/-- The invariant `c` strictly decreases along every simple proper inclusion
in the family `rZss`. -/
theorem semisimpleSupportZeroCount_lt_of_simpleInclusion
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp3 : 3 ≤ p) (hpOdd : Odd p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (X Y : SemisimpleSupportSet (by omega) hf chars)
    (hSimple : SimpleInclusionIn
      (semisimpleCharacterSetFamily (by omega) hf chars) X.1 Y.1) :
    semisimpleSupportZeroCount Y < semisimpleSupportZeroCount X := by
  have hClassification := simpleSupportInclusion_classification hp3 hpOdd hf
    chars X.1 Y.1 X.2 Y.2 hSimple
  cases hClassification with
  | mu sigma j valid hSource hTarget =>
      have hStepStrict : semisimpleCharacterSet (by omega) hf chars sigma ⊂
          semisimpleCharacterSet (by omega) hf chars (sigma.mu hf j valid) := by
        simpa only [hSource, hTarget] using hSimple.1
      have hNoninvertible : sigma.u j ≠ 1 := by
        intro huOne
        have hEq := semisimpleCharacterSet_eq_of_invertibleStep (by omega) hf
          chars (Or.inl ⟨j, valid, huOne, rfl⟩)
        exact hStepStrict.ne hEq
      have hXCount := semisimpleSupportZeroCount_eq hp3 hpOdd hf chars X sigma
        hSource
      have hYCount := semisimpleSupportZeroCount_eq hp3 hpOdd hf chars Y
        (sigma.mu hf j valid) hTarget
      rw [hXCount, hYCount]
      have hCount := sigma.zeroCount_mu_of_noninvertible (by omega) hf j valid
        hNoninvertible
      omega
  | theta sigma j valid hSource hTarget =>
      have hXCount := semisimpleSupportZeroCount_eq hp3 hpOdd hf chars X sigma
        hSource
      have hYCount := semisimpleSupportZeroCount_eq hp3 hpOdd hf chars Y
        (sigma.theta hf j valid) hTarget
      rw [hXCount, hYCount]
      have hCount := sigma.zeroCount_theta (by omega) hf j valid
      omega
  | nu sigma j valid hSource hTarget =>
      have hStepStrict : semisimpleCharacterSet (by omega) hf chars sigma ⊂
          semisimpleCharacterSet (by omega) hf chars
            (sigma.nu (by omega) hf j valid) := by
        simpa only [hSource, hTarget] using hSimple.1
      have hNoninvertible : sigma.u (j + 1) ≠ p := by
        intro huSucc
        have hEq := semisimpleCharacterSet_eq_of_invertibleStep (by omega) hf
          chars (Or.inr ⟨j, valid, huSucc, rfl⟩)
        exact hStepStrict.ne hEq
      have hXCount := semisimpleSupportZeroCount_eq hp3 hpOdd hf chars X sigma
        hSource
      have hYCount := semisimpleSupportZeroCount_eq hp3 hpOdd hf chars Y
        (sigma.nu (by omega) hf j valid) hTarget
      rw [hXCount, hYCount]
      have hCount := sigma.zeroCount_nu_of_noninvertible (by omega) hf j valid
        hNoninvertible
      omega
  | unramifiedCritical t hSource hTarget =>
      have hXCount := semisimpleSupportZeroCount_eq hp3 hpOdd hf chars X
        (PhantomWeight.unramified p f t) hSource
      have hYCount := semisimpleSupportZeroCount_eq hp3 hpOdd hf chars Y
        (PhantomWeight.critical p f t) hTarget
      rw [hXCount, hYCount]
      have hpSubPositive : 0 < p - 1 := by omega
      simp [PhantomWeight.zeroCount, PhantomWeight.unramified,
        PhantomWeight.critical, PhantomWeight.constantWeight,
        Nat.ne_of_gt hpSubPositive]
      omega

/-- For `p,f \ge 2`, the type of phantom weights is finite: each bounded
coordinate is encoded in `Fin (p+1)`, and both cyclic index types are finite. -/
theorem PhantomWeight.finite {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f) :
    Finite (PhantomWeight p f) := by
  letI : NeZero f := ⟨by omega⟩
  letI : NeZero (p ^ f - 1) := ⟨by
    have : 1 < p ^ f := one_lt_pow₀ hp (by omega)
    omega⟩
  let encode : PhantomWeight p f →
      ((ZMod f → Fin (p + 1)) × ZMod (p ^ f - 1)) := fun sigma ↦
    (fun i ↦ ⟨sigma.u i, Nat.lt_succ_of_le (sigma.u_le i)⟩, sigma.t)
  apply Finite.of_injective encode
  intro sigma tau h
  apply PhantomWeight.ext
  · funext i
    exact Fin.ext_iff.mp (congrFun (congrArg Prod.fst h) i)
  · exact congrArg Prod.snd h

/-- The combinatorial family `rZss` is finite, since every member has a
phantom-weight representative. -/
theorem semisimpleSupportSet_finite
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A) :
    Finite (SemisimpleSupportSet hp hf chars) := by
  letI : Finite (PhantomWeight p f) := PhantomWeight.finite hp hf
  apply Finite.of_surjective
    (fun sigma : PhantomWeight p f ↦
      (⟨semisimpleCharacterSet hp hf chars sigma, ⟨sigma, rfl⟩⟩ :
        SemisimpleSupportSet hp hf chars))
  rintro ⟨Y, sigma, hSigma⟩
  refine ⟨sigma, ?_⟩
  apply Subtype.ext
  exact hSigma

/-- A cover relation between members of `rZss` is exactly a simple
inclusion in the ambient family. -/
theorem simpleInclusionIn_of_covBy
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f}
    {chars : FundamentalCharacterSystem p f I A}
    {X Y : SemisimpleSupportSet hp hf chars}
    (hCov : X ⋖ Y) :
    SimpleInclusionIn (semisimpleCharacterSetFamily hp hf chars) X.1 Y.1 := by
  refine ⟨hCov.lt, ?_⟩
  intro Z hZ hBetween
  have hXZ : X < (⟨Z, hZ⟩ : SemisimpleSupportSet hp hf chars) := hBetween.1
  have hZY : (⟨Z, hZ⟩ : SemisimpleSupportSet hp hf chars) < Y := hBetween.2
  exact hCov.2 hXZ hZY

/-- The invariant `c` strictly decreases along every proper inclusion in
`rZss`, by refining it into cover relations in the finite support poset. -/
theorem semisimpleSupportZeroCount_lt_of_properInclusion
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp3 : 3 ≤ p) (hpOdd : Odd p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (X Y : SemisimpleSupportSet (by omega) hf chars)
    (hProper : X.1 ⊂ Y.1) :
    semisimpleSupportZeroCount Y < semisimpleSupportZeroCount X := by
  letI : Finite (SemisimpleSupportSet (by omega) hf chars) :=
    semisimpleSupportSet_finite (by omega) hf chars
  letI : Fintype (SemisimpleSupportSet (by omega) hf chars) := Fintype.ofFinite _
  letI : DecidableLE (SemisimpleSupportSet (by omega) hf chars) :=
    Classical.decRel _
  letI : DecidableLT (SemisimpleSupportSet (by omega) hf chars) :=
    Classical.decRel _
  letI : LocallyFiniteOrder (SemisimpleSupportSet (by omega) hf chars) :=
    Fintype.toLocallyFiniteOrder
  have hChain : Relation.TransGen (· ⋖ ·) X Y :=
    lt_iff_transGen_covBy.mp hProper
  induction hChain with
  | single hCov =>
      exact semisimpleSupportZeroCount_lt_of_simpleInclusion hp3 hpOdd hf chars
        _ _ (simpleInclusionIn_of_covBy hCov)
  | tail hChain hCov ih =>
      have hXB : X < _ :=
        (lt_iff_transGen_covBy (x := X) (y := _)).mpr hChain
      exact (semisimpleSupportZeroCount_lt_of_simpleInclusion hp3 hpOdd hf chars
        _ _ (simpleInclusionIn_of_covBy hCov)).trans
          (ih hXB)

/-- If a member of `rZss` lies properly between two presented supports, the
zero count drops by at least two between the endpoints. -/
theorem zeroCount_add_two_le_of_intermediate
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp3 : 3 ≤ p) (hpOdd : Odd p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma tau : PhantomWeight p f)
    (Z : Set (OrderedCharacterPair I A))
    (hZ : Z ∈ semisimpleCharacterSetFamily (by omega) hf chars)
    (hLeft : semisimpleCharacterSet (by omega) hf chars sigma ⊂ Z)
    (hRight : Z ⊂ semisimpleCharacterSet (by omega) hf chars tau) :
    tau.zeroCount hf + 2 ≤ sigma.zeroCount hf := by
  let X : SemisimpleSupportSet (by omega) hf chars :=
    ⟨semisimpleCharacterSet (by omega) hf chars sigma, ⟨sigma, rfl⟩⟩
  let W : SemisimpleSupportSet (by omega) hf chars := ⟨Z, hZ⟩
  let Y : SemisimpleSupportSet (by omega) hf chars :=
    ⟨semisimpleCharacterSet (by omega) hf chars tau, ⟨tau, rfl⟩⟩
  have hWX := semisimpleSupportZeroCount_lt_of_properInclusion hp3 hpOdd hf
    chars X W hLeft
  have hYW := semisimpleSupportZeroCount_lt_of_properInclusion hp3 hpOdd hf
    chars W Y hRight
  have hXCount := semisimpleSupportZeroCount_eq hp3 hpOdd hf chars X sigma rfl
  have hYCount := semisimpleSupportZeroCount_eq hp3 hpOdd hf chars Y tau rfl
  rw [hXCount] at hWX
  rw [hYCount] at hYW
  omega

/-- A valid `mu_j` support inclusion cannot have an intermediate member of
`rZss`: its zero-count drop is at most one. -/
theorem PhantomWeight.mu_no_intermediate
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp3 : 3 ≤ p) (hpOdd : Odd p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma : PhantomWeight p f) (j : ZMod f) (valid : sigma.MuValid j) :
    ¬ ∃ Z : Set (OrderedCharacterPair I A),
      Z ∈ semisimpleCharacterSetFamily (by omega) hf chars ∧
      semisimpleCharacterSet (by omega) hf chars sigma ⊂ Z ∧
      Z ⊂ semisimpleCharacterSet (by omega) hf chars (sigma.mu hf j valid) := by
  rintro ⟨Z, hZ, hLeft, hRight⟩
  have hGap := zeroCount_add_two_le_of_intermediate hp3 hpOdd hf chars sigma
    (sigma.mu hf j valid) Z hZ hLeft hRight
  have hCount := sigma.zeroCount_mu (by omega) hf j valid
  split at hCount <;> omega

/-- If a valid `theta_j` support inclusion has an intermediate member of
`rZss`, then both affected source coordinates vanish. -/
theorem PhantomWeight.theta_adjacent_zero_of_intermediate
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp3 : 3 ≤ p) (hpOdd : Odd p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma : PhantomWeight p f) (j : ZMod f) (valid : sigma.ThetaValid j)
    (Z : Set (OrderedCharacterPair I A))
    (hZ : Z ∈ semisimpleCharacterSetFamily (by omega) hf chars)
    (hLeft : semisimpleCharacterSet (by omega) hf chars sigma ⊂ Z)
    (hRight : Z ⊂
      semisimpleCharacterSet (by omega) hf chars (sigma.theta hf j valid)) :
    sigma.u j = 0 ∧ sigma.u (j + 1) = 0 := by
  have hGap := zeroCount_add_two_le_of_intermediate hp3 hpOdd hf chars sigma
    (sigma.theta hf j valid) Z hZ hLeft hRight
  have hCount := sigma.zeroCount_theta (by omega) hf j valid
  have huZero : sigma.u j = 0 := by
    by_contra hu
    rw [if_neg hu] at hCount
    omega
  exact ⟨huZero, valid.2⟩

/-- If a valid `nu_j` support inclusion has an intermediate member of
`rZss`, then both affected source coordinates vanish. -/
theorem PhantomWeight.nu_adjacent_zero_of_intermediate
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp3 : 3 ≤ p) (hpOdd : Odd p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma : PhantomWeight p f) (j : ZMod f) (valid : sigma.NuValid j)
    (Z : Set (OrderedCharacterPair I A))
    (hZ : Z ∈ semisimpleCharacterSetFamily (by omega) hf chars)
    (hLeft : semisimpleCharacterSet (by omega) hf chars sigma ⊂ Z)
    (hRight : Z ⊂ semisimpleCharacterSet (by omega) hf chars
      (sigma.nu (by omega) hf j valid)) :
    sigma.u j = 0 ∧ sigma.u (j + 1) = 0 := by
  have hGap := zeroCount_add_two_le_of_intermediate hp3 hpOdd hf chars sigma
    (sigma.nu (by omega) hf j valid) Z hZ hLeft hRight
  have hNoninvertible : sigma.u (j + 1) ≠ p := by
    intro huSucc
    have hCount := sigma.zeroCount_nu_of_invertible (by omega) hf j valid huSucc
    omega
  have hCount := sigma.zeroCount_nu_of_noninvertible (by omega) hf j valid
    hNoninvertible
  have huSuccZero : sigma.u (j + 1) = 0 := by
    by_contra hu
    rw [if_neg hu] at hCount
    omega
  exact ⟨valid, huSuccZero⟩

/-- When the successor coordinate vanishes, the valid `theta_j` and `nu_j`
operations produce exactly the same phantom weight. -/
theorem PhantomWeight.theta_eq_nu_of_successor_zero
    {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (j : ZMod f)
    (thetaValid : sigma.ThetaValid j) (nuValid : sigma.NuValid j)
    (huSucc : sigma.u (j + 1) = 0) :
    sigma.theta hf j thetaValid = sigma.nu hp hf j nuValid := by
  apply PhantomWeight.ext
  · funext i
    by_cases hij : i = j
    · simp [PhantomWeight.theta, PhantomWeight.nu, hij]
    · by_cases hijSucc : i = j + 1
      · subst i
        simp [PhantomWeight.theta, PhantomWeight.nu, hij, huSucc]
      · simp [PhantomWeight.theta, PhantomWeight.nu, hij, hijSucc]
  · simp [PhantomWeight.theta, PhantomWeight.nu, huSucc]

namespace PhantomWeight

/-- The four local coordinate conditions retained in the manuscript while
replacing a phantom weight by an invertibly equivalent representative. -/
def ThetaLocalConditions {p f : Nat} (sigma : PhantomWeight p f)
    (j : ZMod f) : Prop :=
  sigma.u j = 0 ∧ sigma.u (j + 1) = 0 ∧
    sigma.u (j - 1) ≠ 1 ∧ sigma.u (j + 2) ≠ p

/-- Every directed invertible generator has a directed inverse generator. -/
theorem invertibleStep_reverse {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    {sigma tau : PhantomWeight p f}
    (hStep : InvertibleStep hp hf sigma tau) :
    InvertibleStep hp hf tau sigma := by
  rcases hStep with ⟨k, valid, hu, rfl⟩ | ⟨k, valid, hu, rfl⟩
  · rcases sigma.nu_mu_inverse hp hf k hu valid.2 with
      ⟨validMu, validNu, hInverse⟩
    right
    refine ⟨k, ?_, ?_, ?_⟩
    · simpa only using validNu
    have hsucc : k + 1 ≠ k := by
      intro h
      have hone : (1 : ZMod f) ≠ 0 := by
        rw [Ne, ZMod.one_eq_zero_iff]
        omega
      apply hone
      calc
        (1 : ZMod f) = (k + 1) - k := by ring
        _ = 0 := by rw [h]; simp
    · simp [mu, hsucc, valid.2]
    · simpa only using hInverse.symm
  · rcases sigma.mu_nu_inverse hp hf k valid hu with
      ⟨validNu, validMu, hInverse⟩
    left
    refine ⟨k, ?_, ?_, ?_⟩
    · simpa only using validMu
    · have hv : sigma.u k = 0 := valid
      simp [nu, hv]
    · simpa only using hInverse.symm

/-- An invertible generator preserves all four local conditions around the
fixed index `j`. -/
theorem thetaLocalConditions_of_invertibleStep
    {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f)
    {sigma tau : PhantomWeight p f} {j : ZMod f}
    (hStep : InvertibleStep (by omega) hf sigma tau)
    (hLocal : ThetaLocalConditions sigma j) : ThetaLocalConditions tau j := by
  rcases hLocal with ⟨huj, huj1, hujm1, huj2⟩
  rcases hStep with ⟨k, valid, huk, rfl⟩ | ⟨k, valid, huk1, rfl⟩
  · have hkj : k ≠ j := by
      intro h
      subst k
      omega
    have hkj1 : k ≠ j + 1 := by
      intro h
      rw [h, huj1] at huk
      omega
    have hk1j : k + 1 ≠ j := by
      intro h
      have hk : k = j - 1 := by linear_combination h
      rw [hk] at huk
      exact hujm1 huk
    have hk1j1 : k + 1 ≠ j + 1 := by
      intro h
      apply hkj
      linear_combination h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [mu, hkj.symm, hk1j.symm, huj]
    · simp [mu, hkj1.symm, hk1j1.symm, huj1]
    · intro hOne
      by_cases hkm1 : j - 1 = k
      · apply hujm1
        rw [hkm1]
        exact huk
      · by_cases hkm1s : j - 1 = k + 1
        · change (if j - 1 = k then sigma.u (j - 1) - 1
              else if j - 1 = k + 1 then sigma.u (j - 1) + p
              else sigma.u (j - 1)) = 1 at hOne
          rw [if_neg hkm1, if_pos hkm1s] at hOne
          omega
        · have : sigma.u (j - 1) = 1 := by
            simpa [mu, hkm1, hkm1s] using hOne
          exact hujm1 this
    · intro hP
      by_cases hk2 : j + 2 = k
      · subst k
        simp [mu, huk] at hP
        omega
      · by_cases hk2s : j + 2 = k + 1
        · have : k = j + 1 := by
            calc
              k = (k + 1) - 1 := by ring
              _ = (j + 2) - 1 := by rw [← hk2s]
              _ = j + 1 := by ring
          exact hkj1 this
        · have : sigma.u (j + 2) = p := by
            simpa [mu, hk2, hk2s] using hP
          exact huj2 this
  · have hkj : k ≠ j := by
      intro h
      subst k
      rw [huj1] at huk1
      omega
    have hkj1 : k ≠ j + 1 := by
      intro h
      have hk1 : k + 1 = j + 2 := by rw [h]; ring
      rw [hk1] at huk1
      exact huj2 huk1
    have hk1j : k + 1 ≠ j := by
      intro h
      rw [h, huj] at huk1
      omega
    have hk1j1 : k + 1 ≠ j + 1 := by
      intro h
      apply hkj
      linear_combination h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [nu, hkj.symm, hk1j.symm, huj]
    · simp [nu, hkj1.symm, hk1j1.symm, huj1]
    · intro hOne
      by_cases hkm1 : j - 1 = k
      · apply hk1j
        calc
          k + 1 = (j - 1) + 1 := by rw [hkm1]
          _ = j := by ring
      · by_cases hkm1s : j - 1 = k + 1
        · change (if j - 1 = k then sigma.u (j - 1) + 1
              else if j - 1 = k + 1 then p - sigma.u (j - 1)
              else sigma.u (j - 1)) = 1 at hOne
          rw [if_neg hkm1, if_pos hkm1s] at hOne
          have huAt : sigma.u (j - 1) = p := by rw [hkm1s]; exact huk1
          rw [huAt, Nat.sub_self] at hOne
          omega
        · have : sigma.u (j - 1) = 1 := by
            simpa [nu, hkm1, hkm1s] using hOne
          exact hujm1 this
    · intro hP
      by_cases hk2 : j + 2 = k
      · change (if j + 2 = k then sigma.u (j + 2) + 1
              else if j + 2 = k + 1 then p - sigma.u (j + 2)
              else sigma.u (j + 2)) = p at hP
        rw [if_pos hk2] at hP
        have huAt : sigma.u (j + 2) = 0 := by rw [hk2]; exact valid
        rw [huAt] at hP
        omega
      · by_cases hk2s : j + 2 = k + 1
        · change (if j + 2 = k then sigma.u (j + 2) + 1
              else if j + 2 = k + 1 then p - sigma.u (j + 2)
              else sigma.u (j + 2)) = p at hP
          rw [if_neg hk2, if_pos hk2s] at hP
          have huAt : sigma.u (j + 2) = p := by rw [hk2s]; exact huk1
          rw [huAt, Nat.sub_self] at hP
          omega
        · have : sigma.u (j + 2) = p := by
            simpa [nu, hk2, hk2s] using hP
          exact huj2 this

/-- An invertible generator disjoint from the local zero pair commutes with
`theta_j`, so it lifts to an invertible generator after applying `theta_j`. -/
theorem theta_invertibleStep
    {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f)
    {sigma tau : PhantomWeight p f} {j : ZMod f}
    (hStep : InvertibleStep (by omega) hf sigma tau)
    (hLocal : ThetaLocalConditions sigma j)
    (validSigma : sigma.ThetaValid j) (validTau : tau.ThetaValid j) :
    InvertibleStep (by omega) hf (sigma.theta hf j validSigma)
      (tau.theta hf j validTau) := by
  rcases hLocal with ⟨huj, huj1, hujm1, huj2⟩
  rcases hStep with ⟨k, valid, huk, rfl⟩ | ⟨k, valid, huk1, rfl⟩
  · have hkj : k ≠ j := by
      intro h
      subst k
      omega
    have hkj1 : k ≠ j + 1 := by
      intro h
      rw [h, huj1] at huk
      omega
    have hk1j : k + 1 ≠ j := by
      intro h
      have hk : k = j - 1 := by linear_combination h
      rw [hk] at huk
      exact hujm1 huk
    have hk1j1 : k + 1 ≠ j + 1 := by
      intro h
      apply hkj
      linear_combination h
    have validMu : (sigma.theta hf j validSigma).MuValid k := by
      constructor
      · simp [theta, hkj, hkj1, huk]
      · simp [theta, hk1j, hk1j1, valid.2]
    left
    refine ⟨k, validMu, ?_, ?_⟩
    · simp [theta, hkj, hkj1, huk]
    · apply PhantomWeight.ext
      · funext i
        by_cases hij : i = j
        · subst i
          simp [theta, mu, hkj.symm, hk1j.symm]
        · by_cases hij1 : i = j + 1
          · subst i
            simp [theta, mu, hij, hkj1.symm, hk1j1.symm]
          · by_cases hik : i = k
            · subst i
              simp [theta, mu, hkj, hkj1]
            · by_cases hik1 : i = k + 1
              · subst i
                simp [theta, mu, hk1j, hk1j1]
              · simp [theta, mu, hij, hij1, hik, hik1]
      · simp [theta, mu]
  · have hkj : k ≠ j := by
      intro h
      subst k
      rw [huj1] at huk1
      omega
    have hkj1 : k ≠ j + 1 := by
      intro h
      have hk1 : k + 1 = j + 2 := by rw [h]; ring
      rw [hk1] at huk1
      exact huj2 huk1
    have hk1j : k + 1 ≠ j := by
      intro h
      rw [h, huj] at huk1
      omega
    have hk1j1 : k + 1 ≠ j + 1 := by
      intro h
      apply hkj
      linear_combination h
    have validNu : (sigma.theta hf j validSigma).NuValid k := by
      change sigma.u k = 0 at valid
      change (sigma.theta hf j validSigma).u k = 0
      simpa [theta, hkj, hkj1] using valid
    right
    refine ⟨k, validNu, ?_, ?_⟩
    · simp [theta, hk1j, hk1j1, huk1]
    · apply PhantomWeight.ext
      · funext i
        by_cases hij : i = j
        · subst i
          simp [theta, nu, hkj.symm, hk1j.symm]
        · by_cases hij1 : i = j + 1
          · subst i
            simp [theta, nu, hij, hkj1.symm, hk1j1.symm]
          · by_cases hik : i = k
            · subst i
              simp [theta, nu, hkj, hkj1]
            · by_cases hik1 : i = k + 1
              · subst i
                simp [theta, nu, hk1j, hk1j1]
              · simp [theta, nu, hij, hij1, hik, hik1]
      · simp [theta, nu, hk1j, hk1j1]
        ring

/-- The local coordinate conditions are invariant under one invertible
generator, in either direction. -/
theorem thetaLocalConditions_iff_of_invertibleStep
    {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f)
    {sigma tau : PhantomWeight p f} {j : ZMod f}
    (hStep : InvertibleStep (by omega) hf sigma tau) :
    ThetaLocalConditions sigma j ↔ ThetaLocalConditions tau j := by
  constructor
  · exact thetaLocalConditions_of_invertibleStep hp hf hStep
  · exact thetaLocalConditions_of_invertibleStep hp hf
      (invertibleStep_reverse (by omega) hf hStep)

/-- Along generated equivalence, the local conditions remain equivalent and
the two `theta_j` images remain equivalent whenever those conditions hold. -/
theorem theta_equivalent_transport
    {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f)
    {sigma tau : PhantomWeight p f} {j : ZMod f}
    (hEquivalent : Equivalent (by omega) hf sigma tau) :
    (ThetaLocalConditions sigma j ↔ ThetaLocalConditions tau j) ∧
      ∀ (validSigma : sigma.ThetaValid j) (validTau : tau.ThetaValid j),
        ThetaLocalConditions sigma j → ThetaLocalConditions tau j →
        Equivalent (by omega) hf (sigma.theta hf j validSigma)
          (tau.theta hf j validTau) := by
  induction hEquivalent with
  | rel sigma tau hStep =>
      refine ⟨thetaLocalConditions_iff_of_invertibleStep hp hf hStep, ?_⟩
      intro validSigma validTau hSigma _hTau
      exact Relation.EqvGen.rel _ _
        (theta_invertibleStep hp hf hStep hSigma validSigma validTau)
  | refl sigma =>
      refine ⟨Iff.rfl, ?_⟩
      intro validSigma validTau _hSigma _hTau
      have hTheta : sigma.theta hf j validSigma = sigma.theta hf j validTau := rfl
      rw [hTheta]
      exact Relation.EqvGen.refl _
  | symm sigma tau hEquivalent ih =>
      refine ⟨ih.1.symm, ?_⟩
      intro validTau validSigma hTau hSigma
      exact Relation.EqvGen.symm _ _ (ih.2 validSigma validTau hSigma hTau)
  | trans sigma tau upsilon hSigmaTau hTauUpsilon ihSigmaTau ihTauUpsilon =>
      refine ⟨ihSigmaTau.1.trans ihTauUpsilon.1, ?_⟩
      intro validSigma validUpsilon hSigma hUpsilon
      have hTau : ThetaLocalConditions tau j := ihSigmaTau.1.mp hSigma
      have validTau : tau.ThetaValid j := ⟨by
        have hu := hTau.1
        omega, hTau.2.1⟩
      exact Relation.EqvGen.trans _ _ _
        (ihSigmaTau.2 validSigma validTau hSigma hTau)
        (ihTauUpsilon.2 validTau validUpsilon hTau hUpsilon)

/-- The manuscript's equation `eq:equiv-local-nu`: after replacing the
source by any invertibly equivalent representative, the four local coordinate
conditions persist and applying `theta_j` gives an equivalent target. -/
-- KLSposet.PhantomWeight.theta_equivalent_of_equivalent_at_local_zero_pair formalizes \label{eq:equiv-local-nu} in poset.tex.
theorem theta_equivalent_of_equivalent_at_local_zero_pair
    {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f)
    {sigma tau : PhantomWeight p f} (j : ZMod f)
    (hEquivalent : Equivalent (by omega) hf sigma tau)
    (hLocal : ThetaLocalConditions sigma j) :
    ThetaLocalConditions tau j ∧
      ∀ (validSigma : sigma.ThetaValid j) (validTau : tau.ThetaValid j),
        Equivalent (by omega) hf (tau.theta hf j validTau)
          (sigma.theta hf j validSigma) := by
  have hTransport := theta_equivalent_transport hp hf (j := j) hEquivalent
  have hTau := hTransport.1.mp hLocal
  refine ⟨hTau, ?_⟩
  intro validSigma validTau
  exact Relation.EqvGen.symm _ _
    (hTransport.2 validSigma validTau hLocal hTau)

/-- The left exponent of the niveau-one character pair indexed by `J`. -/
noncomputable def niveauOneLeftExponent {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (J : Set (ZMod f)) : ZMod (p ^ f - 1) :=
  sigma.t + niveauOneProfileSum hf sigma J

/-- The local change in a niveau-one left exponent under `theta_j`. -/
noncomputable def thetaNiveauOneShift {p f : Nat} (hf : 2 ≤ f)
    (j : ZMod f) (J : Set (ZMod f)) : ZMod (p ^ f - 1) := by
  classical
  exact (if j ∈ J then 1 else 0) * inversePower p f hf j +
    (if j + 1 ∈ J then 1 else 0) * inversePower p f hf j -
      inversePower p f hf j

/-- Applying `theta_j` changes a niveau-one left exponent by its explicit
local shift. -/
theorem niveauOneLeftExponent_theta {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (j : ZMod f)
    (valid : sigma.ThetaValid j) (J : Set (ZMod f)) :
    niveauOneLeftExponent hf (sigma.theta hf j valid) J =
      niveauOneLeftExponent hf sigma J + thetaNiveauOneShift hf j J := by
  classical
  have hsum : niveauOneProfileSum hf (sigma.theta hf j valid) J =
      niveauOneProfileSum hf sigma J +
        (if j ∈ J then 1 else 0) * inversePower p f hf j +
        (if j + 1 ∈ J then 1 else 0) * inversePower p f hf j := by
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
    have hfun :
        (fun i : ZMod f ↦ ((Profile.niveauOne J).indicator i : Int) *
          (((sigma.theta hf j valid).u i : Nat) : Int)) =
        (fun i : ZMod f ↦ ((Profile.niveauOne J).indicator i : Int) *
          (sigma.u i : Int)) +
        (fun i : ZMod f ↦
          if i = j then (if j ∈ J then 1 else 0)
          else if i = j + 1 then (if j + 1 ∈ J then (p : Int) else 0)
          else 0) := by
      funext i
      by_cases hij : i = j
      · subst i
        by_cases hj : j ∈ J <;>
          simp [theta, Profile.indicator, Profile.Contains, Profile.set, hj]
      · by_cases hij1 : i = j + 1
        · subst i
          by_cases hj1 : j + 1 ∈ J <;>
            simp [theta, Profile.indicator, Profile.Contains, Profile.set,
              hsucc, hj1, valid.2]
        · simp [theta, hij, hij1]
    rw [hfun, translationExponent_add, translationExponent_adjacent]
    split_ifs <;> norm_num
    all_goals rw [inversePower_succ p f hp hf j]
    all_goals ring
  rw [niveauOneLeftExponent, niveauOneLeftExponent, thetaNiveauOneShift, hsum]
  change (sigma.t - inversePower p f hf j) +
      (niveauOneProfileSum hf sigma J +
        (if j ∈ J then 1 else 0) * inversePower p f hf j +
        (if j + 1 ∈ J then 1 else 0) * inversePower p f hf j) = _
  ring

/-- When the two affected coordinates vanish, changing their membership in a
niveau-one profile does not change its source left exponent. -/
theorem niveauOneLeftExponent_eq_of_adjacent_zero
    {p f : Nat} (hf : 2 ≤ f) (sigma : PhantomWeight p f) (j : ZMod f)
    (huj : sigma.u j = 0) (huj1 : sigma.u (j + 1) = 0)
    {J K : Set (ZMod f)}
    (hAway : ∀ i, i ≠ j → i ≠ j + 1 → (i ∈ J ↔ i ∈ K)) :
    niveauOneLeftExponent hf sigma J = niveauOneLeftExponent hf sigma K := by
  rw [niveauOneLeftExponent, niveauOneLeftExponent]
  congr 1
  rw [← translationExponent_niveauOne_indicator,
    ← translationExponent_niveauOne_indicator]
  congr 1
  funext i
  by_cases hij : i = j
  · subst i
    simp [huj]
  · by_cases hij1 : i = j + 1
    · subst i
      simp [huj1]
    · have hi := hAway i hij hij1
      by_cases hiJ : i ∈ J
      · have hiK := hi.mp hiJ
        simp [Profile.indicator, Profile.Contains, Profile.set, hiJ, hiK]
      · have hiK : i ∉ K := by simpa [hiJ] using hi
        simp [Profile.indicator, Profile.Contains, Profile.set, hiJ, hiK]

/-- The manuscript's equation `eq:local-nu-coordinates`: after `theta_j` at
a zero coordinate pair, the set of niveau-one left exponents is exactly the
source set translated independently by `-p⁻ʲ`, `0`, or `p⁻ʲ`. -/
-- KLSposet.PhantomWeight.theta_niveauOneLeftExponent_range formalizes \label{eq:local-nu-coordinates} in poset.tex.
theorem theta_niveauOneLeftExponent_range
    {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (j : ZMod f)
    (valid : sigma.ThetaValid j)
    (huj : sigma.u j = 0) (huj1 : sigma.u (j + 1) = 0) :
    Set.range (niveauOneLeftExponent hf (sigma.theta hf j valid)) =
      Set.image2 (fun x y : ZMod (p ^ f - 1) ↦ x + y)
        (Set.range (niveauOneLeftExponent hf sigma))
        ({-inversePower p f hf j, 0, inversePower p f hf j} :
          Set (ZMod (p ^ f - 1))) := by
  ext x
  constructor
  · rintro ⟨J, rfl⟩
    rw [niveauOneLeftExponent_theta hp hf]
    refine Set.mem_image2_of_mem
      (f := fun x y : ZMod (p ^ f - 1) ↦ x + y) ⟨J, rfl⟩ ?_
    by_cases hj : j ∈ J <;> by_cases hj1 : j + 1 ∈ J <;>
      simp [thetaNiveauOneShift, hj, hj1]
  · intro hx
    rcases hx with ⟨a, ⟨J, rfl⟩, gamma, hGamma, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hGamma
    rcases hGamma with rfl | rfl | rfl
    · let K : Set (ZMod f) := J \ {j, j + 1}
      refine ⟨K, ?_⟩
      rw [niveauOneLeftExponent_theta hp hf]
      have hBase : niveauOneLeftExponent hf sigma K =
          niveauOneLeftExponent hf sigma J := by
        apply niveauOneLeftExponent_eq_of_adjacent_zero hf sigma j huj huj1
        intro i hij hij1
        simp [K, hij, hij1]
      have hjK : j ∉ K := by simp [K]
      have hj1K : j + 1 ∉ K := by simp [K]
      rw [hBase]
      simp [thetaNiveauOneShift, hjK, hj1K]
    · let K : Set (ZMod f) := insert j (J \ {j, j + 1})
      refine ⟨K, ?_⟩
      rw [niveauOneLeftExponent_theta hp hf]
      have hBase : niveauOneLeftExponent hf sigma K =
          niveauOneLeftExponent hf sigma J := by
        apply niveauOneLeftExponent_eq_of_adjacent_zero hf sigma j huj huj1
        intro i hij hij1
        simp [K, hij, hij1]
      have hjK : j ∈ K := by simp [K]
      have hj1K : j + 1 ∉ K := by
        have hsucc : j + 1 ≠ j := by
          intro h
          have hone : (1 : ZMod f) ≠ 0 := by
            rw [Ne, ZMod.one_eq_zero_iff]
            omega
          apply hone
          calc
            (1 : ZMod f) = (j + 1) - j := by ring
            _ = 0 := by rw [h]; simp
        simp [K, hsucc]
      rw [hBase]
      simp [thetaNiveauOneShift, hjK, hj1K]
    · let K : Set (ZMod f) := insert j (insert (j + 1) J)
      refine ⟨K, ?_⟩
      rw [niveauOneLeftExponent_theta hp hf]
      have hBase : niveauOneLeftExponent hf sigma K =
          niveauOneLeftExponent hf sigma J := by
        apply niveauOneLeftExponent_eq_of_adjacent_zero hf sigma j huj huj1
        intro i hij hij1
        simp [K, hij, hij1]
      have hjK : j ∈ K := by simp [K]
      have hj1K : j + 1 ∈ K := by simp [K]
      rw [hBase]
      simp [thetaNiveauOneShift, hjK, hj1K]

end PhantomWeight

end KLSposet
