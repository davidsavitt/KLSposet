import KLSposet.Semisimples

set_option autoImplicit false

namespace KLSposet

/-- Equality of the ordered niveau-one exponent pairs gives the first
profile-sum congruence. -/
theorem niveauOneProfileSum_congr_left {p f : Nat} (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight p f) (J J' : Set (ZMod f))
    (h : profileCharacterExponents hf sigma (.niveauOne J) =
      profileCharacterExponents hf sigma' (.niveauOne J')) :
    niveauOneProfileSum hf sigma J =
      (sigma'.t - sigma.t) + niveauOneProfileSum hf sigma' J' := by
  change OrderedCharacterExponents.niveauOne
      (sigma.t + niveauOneProfileSum hf sigma J)
      (sigma.t + niveauOneProfileSum hf sigma Jᶜ) =
    OrderedCharacterExponents.niveauOne
      (sigma'.t + niveauOneProfileSum hf sigma' J')
      (sigma'.t + niveauOneProfileSum hf sigma' J'ᶜ) at h
  injection h with hleft _
  calc
    niveauOneProfileSum hf sigma J =
        -sigma.t + (sigma.t + niveauOneProfileSum hf sigma J) := by ring
    _ = -sigma.t + (sigma'.t + niveauOneProfileSum hf sigma' J') := by rw [hleft]
    _ = (sigma'.t - sigma.t) + niveauOneProfileSum hf sigma' J' := by ring

/-- Equality of the ordered niveau-one exponent pairs gives the second
profile-sum congruence. -/
theorem niveauOneProfileSum_congr_right {p f : Nat} (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight p f) (J J' : Set (ZMod f))
    (h : profileCharacterExponents hf sigma (.niveauOne J) =
      profileCharacterExponents hf sigma' (.niveauOne J')) :
    niveauOneProfileSum hf sigma Jᶜ =
      (sigma'.t - sigma.t) + niveauOneProfileSum hf sigma' J'ᶜ := by
  change OrderedCharacterExponents.niveauOne
      (sigma.t + niveauOneProfileSum hf sigma J)
      (sigma.t + niveauOneProfileSum hf sigma Jᶜ) =
    OrderedCharacterExponents.niveauOne
      (sigma'.t + niveauOneProfileSum hf sigma' J')
      (sigma'.t + niveauOneProfileSum hf sigma' J'ᶜ) at h
  injection h with _ hright
  calc
    niveauOneProfileSum hf sigma Jᶜ =
        -sigma.t + (sigma.t + niveauOneProfileSum hf sigma Jᶜ) := by ring
    _ = -sigma.t + (sigma'.t + niveauOneProfileSum hf sigma' J'ᶜ) := by rw [hright]
    _ = (sigma'.t - sigma.t) + niveauOneProfileSum hf sigma' J'ᶜ := by ring

/-- Equality of the ordered niveau-two exponent pairs gives the first
profile-sum congruence, with the determinant twist lifted by `q + 1`. -/
theorem niveauTwoProfileSum_congr_left {p f : Nat} (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight p f) (J J' : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) (hJ' : ∀ i, i ∈ J' ↔ i + f ∉ J')
    (h : profileCharacterExponents hf sigma (.niveauTwo J hJ) =
      profileCharacterExponents hf sigma' (.niveauTwo J' hJ')) :
    niveauTwoProfileSum hf sigma J =
      (liftQPlusOne p f sigma'.t - liftQPlusOne p f sigma.t) +
        niveauTwoProfileSum hf sigma' J' := by
  change OrderedCharacterExponents.niveauTwo
      (liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma J)
      (liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma Jᶜ) =
    OrderedCharacterExponents.niveauTwo
      (liftQPlusOne p f sigma'.t + niveauTwoProfileSum hf sigma' J')
      (liftQPlusOne p f sigma'.t + niveauTwoProfileSum hf sigma' J'ᶜ) at h
  injection h with hleft _
  calc
    niveauTwoProfileSum hf sigma J = -liftQPlusOne p f sigma.t +
        (liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma J) := by ring
    _ = -liftQPlusOne p f sigma.t +
        (liftQPlusOne p f sigma'.t + niveauTwoProfileSum hf sigma' J') := by rw [hleft]
    _ = (liftQPlusOne p f sigma'.t - liftQPlusOne p f sigma.t) +
        niveauTwoProfileSum hf sigma' J' := by ring

/-- Equality of the ordered niveau-two exponent pairs gives the second
profile-sum congruence, with the determinant twist lifted by `q + 1`. -/
theorem niveauTwoProfileSum_congr_right {p f : Nat} (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight p f) (J J' : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) (hJ' : ∀ i, i ∈ J' ↔ i + f ∉ J')
    (h : profileCharacterExponents hf sigma (.niveauTwo J hJ) =
      profileCharacterExponents hf sigma' (.niveauTwo J' hJ')) :
    niveauTwoProfileSum hf sigma Jᶜ =
      (liftQPlusOne p f sigma'.t - liftQPlusOne p f sigma.t) +
        niveauTwoProfileSum hf sigma' J'ᶜ := by
  change OrderedCharacterExponents.niveauTwo
      (liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma J)
      (liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma Jᶜ) =
    OrderedCharacterExponents.niveauTwo
      (liftQPlusOne p f sigma'.t + niveauTwoProfileSum hf sigma' J')
      (liftQPlusOne p f sigma'.t + niveauTwoProfileSum hf sigma' J'ᶜ) at h
  injection h with _ hright
  calc
    niveauTwoProfileSum hf sigma Jᶜ = -liftQPlusOne p f sigma.t +
        (liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma Jᶜ) := by ring
    _ = -liftQPlusOne p f sigma.t +
        (liftQPlusOne p f sigma'.t + niveauTwoProfileSum hf sigma' J'ᶜ) := by rw [hright]
    _ = (liftQPlusOne p f sigma'.t - liftQPlusOne p f sigma.t) +
        niveauTwoProfileSum hf sigma' J'ᶜ := by ring

/-- Equality of actual ordered niveau-one character pairs gives the first
profile-sum congruence for a fundamental-character system with exact exponent
realization. -/
-- KLSposet.niveauOneProfileSum_congr_left_of_pair_eq formalizes \label{eq:rhobar-cong} in poset.tex.
theorem niveauOneProfileSum_congr_left_of_pair_eq {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f) (J J' : Set (ZMod f))
    (h : profileCharacterPair hp hf chars sigma (.niveauOne J) =
      profileCharacterPair hp hf chars sigma' (.niveauOne J')) :
    niveauOneProfileSum hf sigma J =
      (sigma'.t - sigma.t) + niveauOneProfileSum hf sigma' J' := by
  apply niveauOneProfileSum_congr_left hf sigma sigma' J J'
  exact niveauOneProfileCharacterExponents_eq_of_pair_eq hp hf chars
    sigma sigma' J J' h

/-- Equality of actual ordered niveau-one character pairs gives the second
profile-sum congruence for a fundamental-character system with exact exponent
realization. -/
-- KLSposet.niveauOneProfileSum_congr_right_of_pair_eq formalizes \label{eq:rhobar-cong-2} in poset.tex.
theorem niveauOneProfileSum_congr_right_of_pair_eq {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f) (J J' : Set (ZMod f))
    (h : profileCharacterPair hp hf chars sigma (.niveauOne J) =
      profileCharacterPair hp hf chars sigma' (.niveauOne J')) :
    niveauOneProfileSum hf sigma Jᶜ =
      (sigma'.t - sigma.t) + niveauOneProfileSum hf sigma' J'ᶜ := by
  apply niveauOneProfileSum_congr_right hf sigma sigma' J J'
  exact niveauOneProfileCharacterExponents_eq_of_pair_eq hp hf chars
    sigma sigma' J J' h

/-- Equality of actual ordered niveau-two character pairs gives the first
profile-sum congruence for a fundamental-character system with exact exponent
realization. -/
-- KLSposet.niveauTwoProfileSum_congr_left_of_pair_eq formalizes \label{eq:rhobar-cong} in poset.tex.
theorem niveauTwoProfileSum_congr_left_of_pair_eq {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f)
    (J J' : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) (hJ' : ∀ i, i ∈ J' ↔ i + f ∉ J')
    (h : profileCharacterPair hp hf chars sigma (.niveauTwo J hJ) =
      profileCharacterPair hp hf chars sigma' (.niveauTwo J' hJ')) :
    niveauTwoProfileSum hf sigma J =
      (liftQPlusOne p f sigma'.t - liftQPlusOne p f sigma.t) +
        niveauTwoProfileSum hf sigma' J' := by
  apply niveauTwoProfileSum_congr_left hf sigma sigma' J J' hJ hJ'
  exact niveauTwoProfileCharacterExponents_eq_of_pair_eq hp hf chars
    sigma sigma' J J' hJ hJ' h

/-- Equality of actual ordered niveau-two character pairs gives the second
profile-sum congruence for a fundamental-character system with exact exponent
realization. -/
-- KLSposet.niveauTwoProfileSum_congr_right_of_pair_eq formalizes \label{eq:rhobar-cong-2} in poset.tex.
theorem niveauTwoProfileSum_congr_right_of_pair_eq {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f)
    (J J' : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) (hJ' : ∀ i, i ∈ J' ↔ i + f ∉ J')
    (h : profileCharacterPair hp hf chars sigma (.niveauTwo J hJ) =
      profileCharacterPair hp hf chars sigma' (.niveauTwo J' hJ')) :
    niveauTwoProfileSum hf sigma Jᶜ =
      (liftQPlusOne p f sigma'.t - liftQPlusOne p f sigma.t) +
        niveauTwoProfileSum hf sigma' J'ᶜ := by
  apply niveauTwoProfileSum_congr_right hf sigma sigma' J J' hJ hJ'
  exact niveauTwoProfileCharacterExponents_eq_of_pair_eq hp hf chars
    sigma sigma' J J' hJ hJ' h

/-- The signed coordinate difference
`epsilon_i ^ J' * u'_i - epsilon_i ^ J * u_i` in niveau one. -/
noncomputable def niveauOneCarryInput {p f : Nat}
    (sigma sigma' : PhantomWeight p f) (J J' : Set (ZMod f))
    (i : ZMod f) : Int :=
  (Profile.niveauOne J').sign i * (sigma'.u i : Int) -
    (Profile.niveauOne J).sign i * (sigma.u i : Int)

/-- The signed coordinate difference in niveau two, with phantom coordinates
extended periodically modulo `f`. -/
noncomputable def niveauTwoCarryInput {p f : Nat} (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight p f)
    (J J' : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) (hJ' : ∀ i, i ∈ J' ↔ i + f ∉ J')
    (i : ZMod (2 * f)) : Int :=
  (Profile.niveauTwo J' hJ').sign i * (sigma'.periodicU hf i : Int) -
    (Profile.niveauTwo J hJ).sign i * (sigma.periodicU hf i : Int)

/-- The signed niveau-two input changes sign after one half-period. -/
theorem niveauTwoCarryInput_antiPeriodic {p f : Nat} (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight p f)
    (J J' : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) (hJ' : ∀ i, i ∈ J' ↔ i + f ∉ J') :
    ∀ i, niveauTwoCarryInput hf sigma sigma' J J' hJ hJ' (i + f) =
      -niveauTwoCarryInput hf sigma sigma' J J' hJ hJ' i := by
  intro i
  have hperiodic (tau : PhantomWeight p f) :
      tau.periodicU hf (i + f) = tau.periodicU hf i := by
    simp only [PhantomWeight.periodicU]
    rw [periodicIndex_eq_castHom, periodicIndex_eq_castHom]
    simp
  have hsign (K : Set (ZMod (2 * f)))
      (hK : ∀ k, k ∈ K ↔ k + f ∉ K) :
      (Profile.niveauTwo (f := f) K hK).sign (i + (f : ZMod (2 * f))) =
        -(Profile.niveauTwo (f := f) K hK).sign i := by
    classical
    by_cases hi : i ∈ K
    · have hif : i + f ∉ K := (hK i).mp hi
      simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hi, hif]
    · have hif : i + f ∈ K := by
        by_contra hnot
        exact hi ((hK i).mpr hnot)
      simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hi, hif]
  simp only [niveauTwoCarryInput, hperiodic]
  rw [hsign J' hJ', hsign J hJ]
  ring

/-- Extend an integer vector from the original cyclic index set to the
doubled index set by `f`-periodicity. -/
def periodicExtend {f : Nat} (hf : 2 ≤ f) (y : ZMod f → Int) :
    ZMod (2 * f) → Int := fun i ↦ y (periodicIndex hf i)

/-- The weighted exponent is compatible with pointwise subtraction. -/
theorem translationExponent_sub {p f : Nat} (hf : 2 ≤ f)
    (a b : ZMod f → Int) :
    translationExponent p f hf (fun i ↦ a i - b i) =
      translationExponent p f hf a - translationExponent p f hf b := by
  simp [translationExponent, sub_mul, Finset.sum_sub_distrib]

/-- The weighted sum of the signed niveau-one coordinates is the difference
between the complementary and selected profile sums. -/
theorem translationExponent_niveauOne_signed {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (J : Set (ZMod f)) :
    translationExponent p f hf
        (fun i ↦ (Profile.niveauOne J).sign i * (sigma.u i : Int)) =
      niveauOneProfileSum hf sigma Jᶜ - niveauOneProfileSum hf sigma J := by
  letI : NeZero f := ⟨by omega⟩
  classical
  simp only [translationExponent, niveauOneProfileSum,
    niveauOneFundamentalExponent, Finset.sum_filter]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ J
  · simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hi]
  · simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hi]

/-- Subtracting the two niveau-one profile congruences makes the signed carry
input have zero weighted residue modulo `p ^ f - 1`. -/
theorem translationExponent_niveauOneCarryInput_eq_zero {p f : Nat} (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight p f) (J J' : Set (ZMod f))
    (h : profileCharacterExponents hf sigma (.niveauOne J) =
      profileCharacterExponents hf sigma' (.niveauOne J')) :
    translationExponent p f hf (niveauOneCarryInput sigma sigma' J J') = 0 := by
  have hleft := niveauOneProfileSum_congr_left hf sigma sigma' J J' h
  have hright := niveauOneProfileSum_congr_right hf sigma sigma' J J' h
  change translationExponent p f hf (fun i ↦
    (Profile.niveauOne J').sign i * (sigma'.u i : Int) -
      (Profile.niveauOne J).sign i * (sigma.u i : Int)) = 0
  rw [translationExponent_sub, translationExponent_niveauOne_signed,
    translationExponent_niveauOne_signed]
  rw [hleft, hright]
  ring

/-- The weighted sum of the coordinates selected by a niveau-one profile is
the corresponding profile sum. -/
theorem translationExponent_niveauOne_indicator {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (J : Set (ZMod f)) :
    translationExponent p f hf
        (fun i ↦ ((Profile.niveauOne J).indicator i : Int) * (sigma.u i : Int)) =
      niveauOneProfileSum hf sigma J := by
  letI : NeZero f := ⟨by omega⟩
  classical
  simp only [translationExponent, niveauOneProfileSum,
    niveauOneFundamentalExponent, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ J
  · simp [Profile.indicator, Profile.Contains, Profile.set, hi]
  · simp [Profile.indicator, Profile.Contains, Profile.set, hi]

/-- Half the pointwise difference between the signed inputs associated to two
niveau-one pairs of profiles. -/
noncomputable def niveauOneCarryHalfDifference {p f : Nat}
    (sigma sigma' : PhantomWeight p f)
    (J J' K K' : Set (ZMod f)) (i : ZMod f) : Int :=
  (((Profile.niveauOne K').indicator i : Int) -
      ((Profile.niveauOne J').indicator i : Int)) * (sigma'.u i : Int) -
    (((Profile.niveauOne K).indicator i : Int) -
      ((Profile.niveauOne J).indicator i : Int)) * (sigma.u i : Int)

/-- The difference of two niveau-one signed inputs is twice their explicit
integral half-difference. -/
theorem niveauOneCarryInput_sub_eq_two_mul_halfDifference {p f : Nat}
    (sigma sigma' : PhantomWeight p f) (J J' K K' : Set (ZMod f)) :
    ∀ i, niveauOneCarryInput sigma sigma' J J' i -
        niveauOneCarryInput sigma sigma' K K' i =
      2 * niveauOneCarryHalfDifference sigma sigma' J J' K K' i := by
  intro i
  classical
  by_cases hiJ : i ∈ J <;> by_cases hiJ' : i ∈ J' <;>
    by_cases hiK : i ∈ K <;> by_cases hiK' : i ∈ K' <;>
    simp [niveauOneCarryInput, niveauOneCarryHalfDifference, Profile.sign,
      Profile.indicator, Profile.Contains, Profile.set, hiJ, hiJ', hiK, hiK'] <;> ring

/-- The half-difference of two niveau-one profile inputs lies in the cyclic
carry lattice whenever both ordered exponent pairs agree. -/
theorem translationExponent_niveauOneCarryHalfDifference_eq_zero {p f : Nat}
    (hf : 2 ≤ f) (sigma sigma' : PhantomWeight p f)
    (J J' K K' : Set (ZMod f))
    (hJ : profileCharacterExponents hf sigma (.niveauOne J) =
      profileCharacterExponents hf sigma' (.niveauOne J'))
    (hK : profileCharacterExponents hf sigma (.niveauOne K) =
      profileCharacterExponents hf sigma' (.niveauOne K')) :
    translationExponent p f hf
      (niveauOneCarryHalfDifference sigma sigma' J J' K K') = 0 := by
  have hleftJ := niveauOneProfileSum_congr_left hf sigma sigma' J J' hJ
  have hleftK := niveauOneProfileSum_congr_left hf sigma sigma' K K' hK
  have hfun : niveauOneCarryHalfDifference sigma sigma' J J' K K' =
      fun i ↦
        (((Profile.niveauOne K').indicator i : Int) * (sigma'.u i : Int) -
          ((Profile.niveauOne J').indicator i : Int) * (sigma'.u i : Int)) -
        (((Profile.niveauOne K).indicator i : Int) * (sigma.u i : Int) -
          ((Profile.niveauOne J).indicator i : Int) * (sigma.u i : Int)) := by
    funext i
    simp only [niveauOneCarryHalfDifference]
    ring
  rw [hfun]
  calc
    translationExponent p f hf (fun i ↦
        (((Profile.niveauOne K').indicator i : Int) * (sigma'.u i : Int) -
          ((Profile.niveauOne J').indicator i : Int) * (sigma'.u i : Int)) -
        (((Profile.niveauOne K).indicator i : Int) * (sigma.u i : Int) -
          ((Profile.niveauOne J).indicator i : Int) * (sigma.u i : Int))) =
      (translationExponent p f hf (fun i ↦
          ((Profile.niveauOne K').indicator i : Int) * (sigma'.u i : Int)) -
        translationExponent p f hf (fun i ↦
          ((Profile.niveauOne J').indicator i : Int) * (sigma'.u i : Int))) -
      (translationExponent p f hf (fun i ↦
          ((Profile.niveauOne K).indicator i : Int) * (sigma.u i : Int)) -
        translationExponent p f hf (fun i ↦
          ((Profile.niveauOne J).indicator i : Int) * (sigma.u i : Int))) := by
        simp only [translationExponent, Int.cast_sub, Int.cast_mul, sub_mul,
          Finset.sum_sub_distrib]
    _ = (niveauOneProfileSum hf sigma' K' - niveauOneProfileSum hf sigma' J') -
        (niveauOneProfileSum hf sigma K - niveauOneProfileSum hf sigma J) := by
      rw [translationExponent_niveauOne_indicator,
        translationExponent_niveauOne_indicator,
        translationExponent_niveauOne_indicator,
        translationExponent_niveauOne_indicator]
    _ = 0 := by
      rw [hleftJ, hleftK]
      ring

/-- The weighted sum of the coordinates selected by a niveau-two profile is
the corresponding profile sum. -/
theorem translationExponent_niveauTwo_indicator {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (J : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) :
    translationExponent p (2 * f) (by omega)
        (fun i ↦ ((Profile.niveauTwo J hJ).indicator i : Int) *
          (sigma.periodicU hf i : Int)) =
      niveauTwoProfileSum hf sigma J := by
  letI : NeZero (2 * f) := ⟨by omega⟩
  classical
  simp only [translationExponent, niveauTwoProfileSum,
    niveauTwoFundamentalExponent, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ J
  · simp [Profile.indicator, Profile.Contains, Profile.set, hi]
  · simp [Profile.indicator, Profile.Contains, Profile.set, hi]

/-- Half the pointwise difference between the signed inputs associated to two
niveau-two pairs of profiles. -/
noncomputable def niveauTwoCarryHalfDifference {p f : Nat} (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight p f)
    (J J' K K' : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) (hJ' : ∀ i, i ∈ J' ↔ i + f ∉ J')
    (hK : ∀ i, i ∈ K ↔ i + f ∉ K) (hK' : ∀ i, i ∈ K' ↔ i + f ∉ K')
    (i : ZMod (2 * f)) : Int :=
  (((Profile.niveauTwo K' hK').indicator i : Int) -
      ((Profile.niveauTwo J' hJ').indicator i : Int)) *
      (sigma'.periodicU hf i : Int) -
    (((Profile.niveauTwo K hK).indicator i : Int) -
      ((Profile.niveauTwo J hJ).indicator i : Int)) *
      (sigma.periodicU hf i : Int)

/-- The difference of two niveau-two signed inputs is twice their explicit
integral half-difference. -/
theorem niveauTwoCarryInput_sub_eq_two_mul_halfDifference {p f : Nat} (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight p f)
    (J J' K K' : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) (hJ' : ∀ i, i ∈ J' ↔ i + f ∉ J')
    (hK : ∀ i, i ∈ K ↔ i + f ∉ K) (hK' : ∀ i, i ∈ K' ↔ i + f ∉ K') :
    ∀ i, niveauTwoCarryInput hf sigma sigma' J J' hJ hJ' i -
        niveauTwoCarryInput hf sigma sigma' K K' hK hK' i =
      2 * niveauTwoCarryHalfDifference hf sigma sigma' J J' K K' hJ hJ' hK hK' i := by
  intro i
  classical
  by_cases hiJ : i ∈ J <;> by_cases hiJ' : i ∈ J' <;>
    by_cases hiK : i ∈ K <;> by_cases hiK' : i ∈ K' <;>
    simp [niveauTwoCarryInput, niveauTwoCarryHalfDifference, Profile.sign,
      Profile.indicator, Profile.Contains, Profile.set, hiJ, hiJ', hiK, hiK'] <;> ring

/-- Half the pointwise difference between a periodically extended niveau-one
signed input and a niveau-two signed input. -/
noncomputable def crossNiveauCarryHalfDifference {p f : Nat} (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight p f)
    (J J' : Set (ZMod f)) (K K' : Set (ZMod (2 * f)))
    (hK : ∀ i, i ∈ K ↔ i + f ∉ K) (hK' : ∀ i, i ∈ K' ↔ i + f ∉ K')
    (i : ZMod (2 * f)) : Int :=
  (((Profile.niveauTwo K' hK').indicator i : Int) -
      ((Profile.niveauOne J').indicator (periodicIndex hf i) : Int)) *
      (sigma'.periodicU hf i : Int) -
    (((Profile.niveauTwo K hK).indicator i : Int) -
      ((Profile.niveauOne J).indicator (periodicIndex hf i) : Int)) *
      (sigma.periodicU hf i : Int)

/-- A periodically extended niveau-one input minus a niveau-two input is
twice the explicit integral cross-niveau half-difference. -/
theorem crossNiveauCarryInput_sub_eq_two_mul_halfDifference {p f : Nat}
    (hf : 2 ≤ f) (sigma sigma' : PhantomWeight p f)
    (J J' : Set (ZMod f)) (K K' : Set (ZMod (2 * f)))
    (hK : ∀ i, i ∈ K ↔ i + f ∉ K) (hK' : ∀ i, i ∈ K' ↔ i + f ∉ K') :
    ∀ i, periodicExtend hf (niveauOneCarryInput sigma sigma' J J') i -
        niveauTwoCarryInput hf sigma sigma' K K' hK hK' i =
      2 * crossNiveauCarryHalfDifference hf sigma sigma' J J' K K' hK hK' i := by
  intro i
  classical
  by_cases hiJ : periodicIndex hf i ∈ J <;>
    by_cases hiJ' : periodicIndex hf i ∈ J' <;>
    by_cases hiK : i ∈ K <;> by_cases hiK' : i ∈ K' <;>
    simp [periodicExtend, niveauOneCarryInput, niveauTwoCarryInput,
      crossNiveauCarryHalfDifference, PhantomWeight.periodicU,
      Profile.sign, Profile.indicator, Profile.Contains, Profile.set,
      hiJ, hiJ', hiK, hiK'] <;> ring

/-- The weighted sum of the signed niveau-two coordinates is the difference
between the complementary and selected profile sums. -/
theorem translationExponent_niveauTwo_signed {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (J : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) :
    translationExponent p (2 * f) (by omega)
        (fun i ↦ (Profile.niveauTwo J hJ).sign i *
          (sigma.periodicU hf i : Int)) =
      niveauTwoProfileSum hf sigma Jᶜ - niveauTwoProfileSum hf sigma J := by
  letI : NeZero (2 * f) := ⟨by omega⟩
  classical
  simp only [translationExponent, niveauTwoProfileSum,
    niveauTwoFundamentalExponent, Finset.sum_filter]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ J
  · simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hi]
  · simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hi]

/-- Subtracting the two niveau-two profile congruences makes the signed carry
input have zero weighted residue modulo `p ^ (2 * f) - 1`. -/
theorem translationExponent_niveauTwoCarryInput_eq_zero {p f : Nat} (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight p f) (J J' : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) (hJ' : ∀ i, i ∈ J' ↔ i + f ∉ J')
    (h : profileCharacterExponents hf sigma (.niveauTwo J hJ) =
      profileCharacterExponents hf sigma' (.niveauTwo J' hJ')) :
    translationExponent p (2 * f) (by omega)
      (niveauTwoCarryInput hf sigma sigma' J J' hJ hJ') = 0 := by
  have hleft := niveauTwoProfileSum_congr_left hf sigma sigma' J J' hJ hJ' h
  have hright := niveauTwoProfileSum_congr_right hf sigma sigma' J J' hJ hJ' h
  change translationExponent p (2 * f) (by omega) (fun i ↦
    (Profile.niveauTwo J' hJ').sign i * (sigma'.periodicU hf i : Int) -
      (Profile.niveauTwo J hJ).sign i * (sigma.periodicU hf i : Int)) = 0
  rw [translationExponent_sub, translationExponent_niveauTwo_signed,
    translationExponent_niveauTwo_signed]
  rw [hleft, hright]
  ring

/-- The half-difference of two niveau-two profile inputs lies in the cyclic
carry lattice whenever both ordered exponent pairs agree. -/
theorem translationExponent_niveauTwoCarryHalfDifference_eq_zero {p f : Nat}
    (hf : 2 ≤ f) (sigma sigma' : PhantomWeight p f)
    (J J' K K' : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) (hJ' : ∀ i, i ∈ J' ↔ i + f ∉ J')
    (hK : ∀ i, i ∈ K ↔ i + f ∉ K) (hK' : ∀ i, i ∈ K' ↔ i + f ∉ K')
    (hExpJ : profileCharacterExponents hf sigma (.niveauTwo J hJ) =
      profileCharacterExponents hf sigma' (.niveauTwo J' hJ'))
    (hExpK : profileCharacterExponents hf sigma (.niveauTwo K hK) =
      profileCharacterExponents hf sigma' (.niveauTwo K' hK')) :
    translationExponent p (2 * f) (by omega)
      (niveauTwoCarryHalfDifference hf sigma sigma' J J' K K' hJ hJ' hK hK') = 0 := by
  have hleftJ := niveauTwoProfileSum_congr_left hf sigma sigma' J J' hJ hJ' hExpJ
  have hleftK := niveauTwoProfileSum_congr_left hf sigma sigma' K K' hK hK' hExpK
  have hfun : niveauTwoCarryHalfDifference hf sigma sigma' J J' K K' hJ hJ' hK hK' =
      fun i ↦
        (((Profile.niveauTwo K' hK').indicator i : Int) *
            (sigma'.periodicU hf i : Int) -
          ((Profile.niveauTwo J' hJ').indicator i : Int) *
            (sigma'.periodicU hf i : Int)) -
        (((Profile.niveauTwo K hK).indicator i : Int) *
            (sigma.periodicU hf i : Int) -
          ((Profile.niveauTwo J hJ).indicator i : Int) *
            (sigma.periodicU hf i : Int)) := by
    funext i
    simp only [niveauTwoCarryHalfDifference]
    ring
  rw [hfun]
  calc
    translationExponent p (2 * f) (by omega) (fun i ↦
        (((Profile.niveauTwo K' hK').indicator i : Int) *
            (sigma'.periodicU hf i : Int) -
          ((Profile.niveauTwo J' hJ').indicator i : Int) *
            (sigma'.periodicU hf i : Int)) -
        (((Profile.niveauTwo K hK).indicator i : Int) *
            (sigma.periodicU hf i : Int) -
          ((Profile.niveauTwo J hJ).indicator i : Int) *
            (sigma.periodicU hf i : Int))) =
      (translationExponent p (2 * f) (by omega) (fun i ↦
          ((Profile.niveauTwo K' hK').indicator i : Int) *
            (sigma'.periodicU hf i : Int)) -
        translationExponent p (2 * f) (by omega) (fun i ↦
          ((Profile.niveauTwo J' hJ').indicator i : Int) *
            (sigma'.periodicU hf i : Int))) -
      (translationExponent p (2 * f) (by omega) (fun i ↦
          ((Profile.niveauTwo K hK).indicator i : Int) *
            (sigma.periodicU hf i : Int)) -
        translationExponent p (2 * f) (by omega) (fun i ↦
          ((Profile.niveauTwo J hJ).indicator i : Int) *
            (sigma.periodicU hf i : Int))) := by
        simp only [translationExponent, Int.cast_sub, Int.cast_mul, sub_mul,
          Finset.sum_sub_distrib]
    _ = (niveauTwoProfileSum hf sigma' K' - niveauTwoProfileSum hf sigma' J') -
        (niveauTwoProfileSum hf sigma K - niveauTwoProfileSum hf sigma J) := by
      rw [translationExponent_niveauTwo_indicator,
        translationExponent_niveauTwo_indicator,
        translationExponent_niveauTwo_indicator,
        translationExponent_niveauTwo_indicator]
    _ = 0 := by
      rw [hleftJ, hleftK]
      ring

/-- A niveau-one signed coordinate difference has absolute value at most `2p`. -/
theorem niveauOneCarryInput_abs_le {p f : Nat}
    (sigma sigma' : PhantomWeight p f) (J J' : Set (ZMod f))
    (i : ZMod f) : |niveauOneCarryInput sigma sigma' J J' i| ≤ 2 * (p : Int) := by
  have hu : |(sigma.u i : Int)| ≤ (p : Int) := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast sigma.u_le i
  have hu' : |(sigma'.u i : Int)| ≤ (p : Int) := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast sigma'.u_le i
  calc
    |niveauOneCarryInput sigma sigma' J J' i| ≤
        |(Profile.niveauOne J').sign i * (sigma'.u i : Int)| +
          |(Profile.niveauOne J).sign i * (sigma.u i : Int)| := by
      simpa [niveauOneCarryInput, sub_eq_add_neg] using
        abs_add_le
          ((Profile.niveauOne J').sign i * (sigma'.u i : Int))
          (-((Profile.niveauOne J).sign i * (sigma.u i : Int)))
    _ = |(sigma'.u i : Int)| + |(sigma.u i : Int)| := by
      rw [abs_mul, abs_mul, Profile.abs_sign, Profile.abs_sign]
      simp
    _ ≤ 2 * (p : Int) := by linarith

/-- A niveau-two signed coordinate difference has absolute value at most `2p`. -/
theorem niveauTwoCarryInput_abs_le {p f : Nat} (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight p f)
    (J J' : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) (hJ' : ∀ i, i ∈ J' ↔ i + f ∉ J')
    (i : ZMod (2 * f)) :
    |niveauTwoCarryInput hf sigma sigma' J J' hJ hJ' i| ≤ 2 * (p : Int) := by
  have hu : |(sigma.periodicU hf i : Int)| ≤ (p : Int) := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast sigma.u_le (periodicIndex hf i)
  have hu' : |(sigma'.periodicU hf i : Int)| ≤ (p : Int) := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast sigma'.u_le (periodicIndex hf i)
  calc
    |niveauTwoCarryInput hf sigma sigma' J J' hJ hJ' i| ≤
        |(Profile.niveauTwo J' hJ').sign i *
            (sigma'.periodicU hf i : Int)| +
          |(Profile.niveauTwo J hJ).sign i *
            (sigma.periodicU hf i : Int)| := by
      simpa [niveauTwoCarryInput, sub_eq_add_neg] using
        abs_add_le
          ((Profile.niveauTwo J' hJ').sign i *
            (sigma'.periodicU hf i : Int))
          (-((Profile.niveauTwo J hJ).sign i *
            (sigma.periodicU hf i : Int)))
    _ = |(sigma'.periodicU hf i : Int)| + |(sigma.periodicU hf i : Int)| := by
      rw [abs_mul, abs_mul, Profile.abs_sign, Profile.abs_sign]
      simp
    _ ≤ 2 * (p : Int) := by linarith

/-- Vanishing of the niveau-one signed input at an index is equivalent to
equality of the two coordinates, with profile membership agreeing whenever
that common coordinate is nonzero. -/
theorem niveauOneCarryInput_eq_zero_iff {p f : Nat}
    (sigma sigma' : PhantomWeight p f) (J J' : Set (ZMod f)) (i : ZMod f) :
    niveauOneCarryInput sigma sigma' J J' i = 0 ↔
      sigma.u i = sigma'.u i ∧
        (sigma.u i ≠ 0 → (i ∈ J ↔ i ∈ J')) := by
  classical
  by_cases hi : i ∈ J <;> by_cases hi' : i ∈ J' <;>
    simp [niveauOneCarryInput, Profile.sign, Profile.indicator,
      Profile.Contains, Profile.set, hi, hi'] <;> omega

/-- Vanishing of the niveau-two signed input has the analogous pointwise
coordinate and profile-membership characterization. -/
theorem niveauTwoCarryInput_eq_zero_iff {p f : Nat} (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight p f)
    (J J' : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) (hJ' : ∀ i, i ∈ J' ↔ i + f ∉ J')
    (i : ZMod (2 * f)) :
    niveauTwoCarryInput hf sigma sigma' J J' hJ hJ' i = 0 ↔
      sigma.periodicU hf i = sigma'.periodicU hf i ∧
        (sigma.periodicU hf i ≠ 0 → (i ∈ J ↔ i ∈ J')) := by
  classical
  by_cases hi : i ∈ J <;> by_cases hi' : i ∈ J' <;>
    simp [niveauTwoCarryInput, Profile.sign, Profile.indicator,
      Profile.Contains, Profile.set, hi, hi'] <;> omega

/-- At `p = 3`, a niveau-one signed input is six exactly when both coordinates
are three, the first profile contains the index, and the second does not. -/
theorem niveauOneCarryInput_eq_six_iff {f : Nat}
    (sigma sigma' : PhantomWeight 3 f) (J J' : Set (ZMod f)) (i : ZMod f) :
    niveauOneCarryInput sigma sigma' J J' i = 6 ↔
      sigma.u i = 3 ∧ sigma'.u i = 3 ∧ i ∈ J ∧ i ∉ J' := by
  have hu := sigma.u_le i
  have hu' := sigma'.u_le i
  classical
  by_cases hi : i ∈ J <;> by_cases hi' : i ∈ J' <;>
    simp [niveauOneCarryInput, Profile.sign, Profile.indicator,
      Profile.Contains, Profile.set, hi, hi'] <;> omega

/-- At `p = 3`, a niveau-one signed input is minus six exactly when both
coordinates are three, the second profile contains the index, and the first does not. -/
theorem niveauOneCarryInput_eq_neg_six_iff {f : Nat}
    (sigma sigma' : PhantomWeight 3 f) (J J' : Set (ZMod f)) (i : ZMod f) :
    niveauOneCarryInput sigma sigma' J J' i = -6 ↔
      sigma.u i = 3 ∧ sigma'.u i = 3 ∧ i ∉ J ∧ i ∈ J' := by
  have hu := sigma.u_le i
  have hu' := sigma'.u_le i
  classical
  by_cases hi : i ∈ J <;> by_cases hi' : i ∈ J' <;>
    simp [niveauOneCarryInput, Profile.sign, Profile.indicator,
      Profile.Contains, Profile.set, hi, hi'] <;> omega

/-- At `p = 3`, the niveau-two signed input is six exactly under the same
pointwise coordinate and membership conditions as in niveau one. -/
theorem niveauTwoCarryInput_eq_six_iff {f : Nat} (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight 3 f) (J J' : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) (hJ' : ∀ i, i ∈ J' ↔ i + f ∉ J')
    (i : ZMod (2 * f)) :
    niveauTwoCarryInput hf sigma sigma' J J' hJ hJ' i = 6 ↔
      sigma.periodicU hf i = 3 ∧ sigma'.periodicU hf i = 3 ∧
        i ∈ J ∧ i ∉ J' := by
  have hu : sigma.periodicU hf i ≤ 3 := sigma.u_le (periodicIndex hf i)
  have hu' : sigma'.periodicU hf i ≤ 3 := sigma'.u_le (periodicIndex hf i)
  classical
  by_cases hi : i ∈ J <;> by_cases hi' : i ∈ J' <;>
    simp [niveauTwoCarryInput, Profile.sign, Profile.indicator,
      Profile.Contains, Profile.set, hi, hi'] <;> omega

/-- At `p = 3`, the niveau-two signed input is minus six exactly under the
opposite pointwise membership conditions. -/
theorem niveauTwoCarryInput_eq_neg_six_iff {f : Nat} (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight 3 f) (J J' : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) (hJ' : ∀ i, i ∈ J' ↔ i + f ∉ J')
    (i : ZMod (2 * f)) :
    niveauTwoCarryInput hf sigma sigma' J J' hJ hJ' i = -6 ↔
      sigma.periodicU hf i = 3 ∧ sigma'.periodicU hf i = 3 ∧
        i ∉ J ∧ i ∈ J' := by
  have hu : sigma.periodicU hf i ≤ 3 := sigma.u_le (periodicIndex hf i)
  have hu' : sigma'.periodicU hf i ≤ 3 := sigma'.u_le (periodicIndex hf i)
  classical
  by_cases hi : i ∈ J <;> by_cases hi' : i ∈ J' <;>
    simp [niveauTwoCarryInput, Profile.sign, Profile.indicator,
      Profile.Contains, Profile.set, hi, hi'] <;> omega

/-- The cyclic carry equation `y_i = p x_{i-1} - x_i`. -/
def CarryEquation (p : Nat) {n : Nat} (y x : ZMod n → Int) : Prop :=
  ∀ i, y i = (p : Int) * x (i - 1) - x i

/-- Periodically extending both sides of an `f`-cyclic carry equation gives a
carry equation on the doubled cycle. -/
theorem carryEquation_periodicExtend {p f : Nat} (hf : 2 ≤ f)
    {y x : ZMod f → Int} (hx : CarryEquation p y x) :
    CarryEquation p (periodicExtend hf y) (periodicExtend hf x) := by
  intro i
  change y (periodicIndex hf i) =
    (p : Int) * x (periodicIndex hf (i - 1)) - x (periodicIndex hf i)
  rw [periodicIndex_sub_one]
  exact hx (periodicIndex hf i)

/-- If all niveau-one carries vanish, the phantom coordinates agree and the
profiles agree at every nonzero coordinate. -/
theorem niveauOneZeroCarry_identifies_coordinates {p f : Nat}
    (sigma sigma' : PhantomWeight p f) (J J' : Set (ZMod f))
    (hx : CarryEquation p (niveauOneCarryInput sigma sigma' J J') (fun _ ↦ 0)) :
    (∀ i, sigma.u i = sigma'.u i) ∧
      ∀ i, sigma.u i ≠ 0 → (i ∈ J ↔ i ∈ J') := by
  have hzero (i : ZMod f) : niveauOneCarryInput sigma sigma' J J' i = 0 := by
    simpa using hx i
  constructor
  · intro i
    exact (niveauOneCarryInput_eq_zero_iff sigma sigma' J J' i).mp (hzero i) |>.1
  · intro i hi
    exact (niveauOneCarryInput_eq_zero_iff sigma sigma' J J' i).mp (hzero i) |>.2 hi

/-- Identical coordinates and profile membership on their nonzero support give
identical niveau-one profile sums. -/
theorem niveauOneProfileSum_eq_of_coordinates_and_support {p f : Nat}
    (hf : 2 ≤ f) (sigma sigma' : PhantomWeight p f)
    (J J' : Set (ZMod f)) (hu : ∀ i, sigma.u i = sigma'.u i)
    (hmem : ∀ i, sigma.u i ≠ 0 → (i ∈ J ↔ i ∈ J')) :
    niveauOneProfileSum hf sigma J = niveauOneProfileSum hf sigma' J' := by
  letI : NeZero f := ⟨by omega⟩
  classical
  simp only [niveauOneProfileSum]
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hz : sigma.u i = 0
  · have hz' : sigma'.u i = 0 := by rw [← hu i, hz]
    simp [hz, hz']
  · have hi := hmem i hz
    by_cases hJ : i ∈ J
    · have hJ' := hi.mp hJ
      simp [hJ, hJ', hu i]
    · have hJ' : i ∉ J' := by simpa [hJ] using hi
      simp [hJ, hJ']

/-- If all niveau-two carries vanish, the phantom coordinates agree and the
niveau-two profiles agree at every nonzero periodic coordinate. -/
theorem niveauTwoZeroCarry_identifies_coordinates {p f : Nat}
    (hf : 2 ≤ f) (sigma sigma' : PhantomWeight p f)
    (J J' : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) (hJ' : ∀ i, i ∈ J' ↔ i + f ∉ J')
    (hx : CarryEquation p (niveauTwoCarryInput hf sigma sigma' J J' hJ hJ')
      (fun _ => 0)) :
    (∀ i, sigma.u i = sigma'.u i) ∧
      ∀ i, sigma.periodicU hf i ≠ 0 → (i ∈ J ↔ i ∈ J') := by
  letI : NeZero f := ⟨by omega⟩
  have hzero (i : ZMod (2 * f)) :
      niveauTwoCarryInput hf sigma sigma' J J' hJ hJ' i = 0 := by
    simpa using hx i
  have hperiodic (i : ZMod (2 * f)) :
      sigma.periodicU hf i = sigma'.periodicU hf i :=
    (niveauTwoCarryInput_eq_zero_iff hf sigma sigma' J J' hJ hJ' i).mp
      (hzero i) |>.1
  constructor
  · intro i
    have hi := hperiodic (i.val : ZMod (2 * f))
    simp only [PhantomWeight.periodicU] at hi
    rw [periodicIndex_natCast hf i.val i.val_lt] at hi
    simpa only [ZMod.natCast_zmod_val] using hi
  · intro i hi
    exact (niveauTwoCarryInput_eq_zero_iff hf sigma sigma' J J' hJ hJ' i).mp
      (hzero i) |>.2 hi

/-- Identical coordinates and niveau-two profile membership on their nonzero
support give identical niveau-two profile sums. -/
theorem niveauTwoProfileSum_eq_of_coordinates_and_support {p f : Nat}
    (hf : 2 ≤ f) (sigma sigma' : PhantomWeight p f)
    (J J' : Set (ZMod (2 * f))) (hu : ∀ i, sigma.u i = sigma'.u i)
    (hmem : ∀ i, sigma.periodicU hf i ≠ 0 → (i ∈ J ↔ i ∈ J')) :
    niveauTwoProfileSum hf sigma J = niveauTwoProfileSum hf sigma' J' := by
  letI : NeZero (2 * f) := ⟨by omega⟩
  classical
  simp only [niveauTwoProfileSum]
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have hui : sigma.periodicU hf i = sigma'.periodicU hf i := by
    simpa only [PhantomWeight.periodicU] using hu (periodicIndex hf i)
  by_cases hz : sigma.periodicU hf i = 0
  · have hz' : sigma'.periodicU hf i = 0 := by rw [← hui, hz]
    simp [hz, hz']
  · have hi := hmem i hz
    by_cases hJ : i ∈ J
    · have hJ' := hi.mp hJ
      simp [hJ, hJ', hui]
    · have hJ' : i ∉ J' := by simpa [hJ] using hi
      simp [hJ, hJ']

/-- With the determinant exponents also equal, a vanishing niveau-one carry
identifies the two phantom weights. -/
theorem phantomWeight_eq_of_niveauOne_zero_carry {p f : Nat}
    (sigma sigma' : PhantomWeight p f) (J J' : Set (ZMod f))
    (hx : CarryEquation p (niveauOneCarryInput sigma sigma' J J') (fun _ ↦ 0))
    (ht : sigma.t = sigma'.t) : sigma = sigma' := by
  apply PhantomWeight.ext
  · funext i
    exact (niveauOneZeroCarry_identifies_coordinates sigma sigma' J J' hx).1 i
  · exact ht

/-- Actual niveau-one character equality supplies the determinant-exponent
equality omitted from the pointwise zero-carry calculation. -/
theorem niveauOneZeroCarry_determinantExponent_eq_of_pair_eq
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 2 ≤ p) (hf : 2 ≤ f) (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f) (J J' : Set (ZMod f))
    (hpair : profileCharacterPair hp hf chars sigma (.niveauOne J) =
      profileCharacterPair hp hf chars sigma' (.niveauOne J'))
    (hx : CarryEquation p (niveauOneCarryInput sigma sigma' J J') (fun _ => 0)) :
    sigma.t = sigma'.t := by
  rcases niveauOneZeroCarry_identifies_coordinates sigma sigma' J J' hx with
    ⟨hu, hmem⟩
  have hsum := niveauOneProfileSum_eq_of_coordinates_and_support
    hf sigma sigma' J J' hu hmem
  have hcongr := niveauOneProfileSum_congr_left_of_pair_eq hp hf chars
    sigma sigma' J J' hpair
  rw [hsum] at hcongr
  have hdiff : sigma'.t - sigma.t = 0 := by
    apply add_right_cancel (b := niveauOneProfileSum hf sigma' J')
    simpa using hcongr.symm
  exact (sub_eq_zero.mp hdiff).symm

/-- The full niveau-one form of the all-zero-carry remark, starting from
actual ordered character equality. -/
-- KLSposet.phantomWeight_eq_of_niveauOne_zero_carry_of_pair_eq formalizes \label{rem:all-zero} in poset.tex.
theorem phantomWeight_eq_of_niveauOne_zero_carry_of_pair_eq
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 2 ≤ p) (hf : 2 ≤ f) (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f) (J J' : Set (ZMod f))
    (hpair : profileCharacterPair hp hf chars sigma (.niveauOne J) =
      profileCharacterPair hp hf chars sigma' (.niveauOne J'))
    (hx : CarryEquation p (niveauOneCarryInput sigma sigma' J J') (fun _ => 0)) :
    sigma = sigma' := by
  exact phantomWeight_eq_of_niveauOne_zero_carry sigma sigma' J J' hx
    (niveauOneZeroCarry_determinantExponent_eq_of_pair_eq
      hp hf chars sigma sigma' J J' hpair hx)

/-- Actual niveau-two character equality likewise recovers equality of the
original determinant exponents from a vanishing niveau-two carry. -/
theorem niveauTwoZeroCarry_determinantExponent_eq_of_pair_eq
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 2 ≤ p) (hf : 2 ≤ f) (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f) (J J' : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) (hJ' : ∀ i, i ∈ J' ↔ i + f ∉ J')
    (hpair : profileCharacterPair hp hf chars sigma (.niveauTwo J hJ) =
      profileCharacterPair hp hf chars sigma' (.niveauTwo J' hJ'))
    (hx : CarryEquation p (niveauTwoCarryInput hf sigma sigma' J J' hJ hJ')
      (fun _ => 0)) :
    sigma.t = sigma'.t := by
  rcases niveauTwoZeroCarry_identifies_coordinates hf sigma sigma' J J'
    hJ hJ' hx with ⟨hu, hmem⟩
  have hsum := niveauTwoProfileSum_eq_of_coordinates_and_support
    hf sigma sigma' J J' hu hmem
  have hcongr := niveauTwoProfileSum_congr_left_of_pair_eq hp hf chars
    sigma sigma' J J' hJ hJ' hpair
  rw [hsum] at hcongr
  have hdiff : liftQPlusOne p f sigma'.t - liftQPlusOne p f sigma.t = 0 := by
    apply add_right_cancel (b := niveauTwoProfileSum hf sigma' J')
    simpa using hcongr.symm
  have hlift : liftQPlusOne p f sigma.t = liftQPlusOne p f sigma'.t :=
    (sub_eq_zero.mp hdiff).symm
  apply chars.niveauOneExactOrder
  have hchar := congrArg (niveauTwoExponentCharacter hp hf chars) hlift
  have hchar' : niveauOneExponentCharacter hp hf chars sigma.t =
      niveauOneExponentCharacter hp hf chars sigma'.t := by
    simpa only [← niveauOneExponentCharacter_eq_niveauTwo_liftQPlusOne] using hchar
  exact hchar'

/-- The full niveau-two form of the all-zero-carry remark, starting from
actual ordered character equality. -/
-- KLSposet.phantomWeight_eq_of_niveauTwo_zero_carry_of_pair_eq formalizes \label{rem:all-zero} in poset.tex.
theorem phantomWeight_eq_of_niveauTwo_zero_carry_of_pair_eq
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 2 ≤ p) (hf : 2 ≤ f) (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f) (J J' : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) (hJ' : ∀ i, i ∈ J' ↔ i + f ∉ J')
    (hpair : profileCharacterPair hp hf chars sigma (.niveauTwo J hJ) =
      profileCharacterPair hp hf chars sigma' (.niveauTwo J' hJ'))
    (hx : CarryEquation p (niveauTwoCarryInput hf sigma sigma' J J' hJ hJ')
      (fun _ => 0)) :
    sigma = sigma' := by
  apply PhantomWeight.ext
  · funext i
    exact (niveauTwoZeroCarry_identifies_coordinates hf sigma sigma' J J'
      hJ hJ' hx).1 i
  · exact niveauTwoZeroCarry_determinantExponent_eq_of_pair_eq
      hp hf chars sigma sigma' J J' hJ hJ' hpair hx

/-- Horner evaluation of the weighted prefix
`y_0 * p^(k-1) + ... + y_(k-1)`. -/
def cyclicWeightedSumAux (p n : Nat) (y : ZMod n → Int) : Nat → Int
  | 0 => 0
  | k + 1 => (p : Int) * cyclicWeightedSumAux p n y k + y k

/-- The cyclic weighted sum, normalized by one invertible power of `p` from
the displayed sum in the manuscript. -/
def cyclicWeightedSum (p n : Nat) (y : ZMod n → Int) : Int :=
  cyclicWeightedSumAux p n y n

/-- The displayed manuscript weighting
`p^n y_0 + p^(n-1) y_1 + ... + p y_(n-1)`. -/
def manuscriptCyclicWeightedSum (p n : Nat) (y : ZMod n → Int) : Int :=
  (p : Int) * cyclicWeightedSum p n y

/-- Horner evaluation agrees with the explicit descending-power sum. -/
theorem cyclicWeightedSumAux_eq_sum_range (p n : Nat) (y : ZMod n → Int)
    (k : Nat) :
    cyclicWeightedSumAux p n y k =
      ∑ j ∈ Finset.range k, (p : Int) ^ (k - 1 - j) * y j := by
  induction k with
  | zero => simp [cyclicWeightedSumAux]
  | succ k ih =>
      rw [cyclicWeightedSumAux, ih, Finset.sum_range_succ, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        have hjlt := Finset.mem_range.mp hj
        rw [show k + 1 - 1 - j = (k - 1 - j) + 1 by omega, pow_succ]
        ring
      · simp

/-- The displayed cyclic weighted sum is the direct sum with coefficient
`p ^ (n - j)` at index `j`. -/
theorem manuscriptCyclicWeightedSum_eq_sum_range {p n : Nat}
    (y : ZMod n → Int) :
    manuscriptCyclicWeightedSum p n y =
      ∑ j ∈ Finset.range n, (p : Int) ^ (n - j) * y j := by
  rw [manuscriptCyclicWeightedSum, cyclicWeightedSum,
    cyclicWeightedSumAux_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjlt := Finset.mem_range.mp hj
  rw [show n - j = (n - 1 - j) + 1 by omega, pow_succ]
  ring

/-- On the doubled cycle, the manuscript weighted sum of an `f`-periodic
vector is multiplied by exactly `p ^ f + 1`. -/
theorem manuscriptCyclicWeightedSum_periodicExtend {p f : Nat}
    (hf : 2 ≤ f) (y : ZMod f → Int) :
    manuscriptCyclicWeightedSum p (2 * f) (periodicExtend hf y) =
      ((p : Int) ^ f + 1) * manuscriptCyclicWeightedSum p f y := by
  rw [manuscriptCyclicWeightedSum_eq_sum_range,
    manuscriptCyclicWeightedSum_eq_sum_range]
  have hrange : Finset.range (2 * f) = Finset.range (f + f) := by
    congr 1
    omega
  rw [hrange, Finset.sum_range_add]
  simp only [periodicExtend]
  have hfirst :
      (∑ j ∈ Finset.range f,
          (p : Int) ^ (2 * f - j) *
            y (periodicIndex hf (j : ZMod (2 * f)))) =
        (p : Int) ^ f *
          ∑ j ∈ Finset.range f, (p : Int) ^ (f - j) * y (j : ZMod f) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt := Finset.mem_range.mp hj
    rw [periodicIndex_natCast hf j hjlt]
    rw [show 2 * f - j = f + (f - j) by omega, pow_add]
    ring
  have hsecond :
      (∑ j ∈ Finset.range f,
          (p : Int) ^ (2 * f - (f + j)) *
            y (periodicIndex hf ((f + j : Nat) : ZMod (2 * f)))) =
        ∑ j ∈ Finset.range f, (p : Int) ^ (f - j) * y (j : ZMod f) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt := Finset.mem_range.mp hj
    rw [periodicIndex_add_natCast hf j]
    congr 2
    omega
  rw [hfirst, hsecond]
  ring

/-- Casting the manuscript's integer weighted sum modulo `p ^ n - 1`
recovers the weighted residue `translationExponent`. -/
theorem manuscriptCyclicWeightedSum_cast {p n : Nat} (hn : 2 ≤ n)
    (y : ZMod n → Int) :
    (manuscriptCyclicWeightedSum p n y : ZMod (p ^ n - 1)) =
      translationExponent p n hn y := by
  letI : NeZero n := ⟨by omega⟩
  rw [manuscriptCyclicWeightedSum_eq_sum_range]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    Finset.sum_range]
  rw [translationExponent]
  let e : Fin n ≃ ZMod n :=
    { toFun := fun i ↦ (i.val : ZMod n)
      invFun := fun i ↦ ⟨i.val, i.val_lt⟩
      left_inv := by
        intro i
        apply Fin.ext
        change (i.val : ZMod n).val = i.val
        exact ZMod.val_natCast_of_lt i.isLt
      right_inv := by
        intro i
        exact ZMod.natCast_zmod_val i }
  apply Fintype.sum_equiv e
  intro i
  have hei : e i = (i.val : ZMod n) := by rfl
  rw [hei]
  dsimp only [inversePower]
  rw [ZMod.val_natCast_of_lt i.isLt]
  ring

/-- Twice the normalized weighted sum of the constant-three vector is the
geometric-series expression used in the exceptional `p = 3` calculation. -/
theorem cyclicWeightedSumAux_const_three (f k : Nat) :
    2 * cyclicWeightedSumAux 3 f (fun _ : ZMod f => 3) k =
      3 * ((3 : Int) ^ k - 1) := by
  induction k with
  | zero => simp [cyclicWeightedSumAux]
  | succ k ih =>
      simp only [cyclicWeightedSumAux]
      rw [pow_succ]
      calc
        2 * ((3 : Int) * cyclicWeightedSumAux 3 f (fun _ => 3) k + 3) =
            3 * (2 * cyclicWeightedSumAux 3 f (fun _ => 3) k) + 6 := by ring
        _ = 3 * (3 * ((3 : Int) ^ k - 1)) + 6 := by rw [ih]
        _ = 3 * ((3 : Int) ^ k * 3 - 1) := by ring

/-- The natural number `(3^f - 1) / 2` is exactly half of `3^f - 1`. -/
theorem threePowerHalf_double (f : Nat) :
    2 * ((3 ^ f - 1) / 2) = 3 ^ f - 1 := by
  apply Nat.two_mul_div_two_of_even
  have hoddpow : Odd (3 ^ f : Nat) := Odd.pow (by norm_num : Odd (3 : Nat))
  exact Nat.Odd.sub_odd hoddpow (by norm_num : Odd (1 : Nat))

/-- If every coordinate is three, the full niveau-one profile contributes the
unique element `(3^f - 1) / 2` of order two. -/
theorem niveauOneProfileSum_all_three_univ (f : Nat) (hf : 2 ≤ f)
    (sigma : PhantomWeight 3 f) (hu : ∀ i, sigma.u i = 3) :
    niveauOneProfileSum hf sigma Set.univ =
      (((3 ^ f - 1) / 2 : Nat) : ZMod (3 ^ f - 1)) := by
  let half : Nat := (3 ^ f - 1) / 2
  have hhalfNat : 2 * half = 3 ^ f - 1 := threePowerHalf_double f
  have hhalfInt : 2 * (half : Int) = (3 : Int) ^ f - 1 := by
    have hone : 1 ≤ 3 ^ f := one_le_pow₀ (by omega)
    calc
      2 * (half : Int) = ((2 * half : Nat) : Int) := by norm_num
      _ = ((3 ^ f - 1 : Nat) : Int) := by rw [hhalfNat]
      _ = (3 : Int) ^ f - 1 := by
        rw [Int.natCast_sub hone, Int.natCast_pow]
        norm_num
  have haux := cyclicWeightedSumAux_const_three f f
  have hweighted :
      manuscriptCyclicWeightedSum 3 f (fun _ : ZMod f => 3) =
        9 * (half : Int) := by
    simp only [manuscriptCyclicWeightedSum, cyclicWeightedSum]
    apply (mul_left_cancel₀ (by norm_num : (2 : Int) ≠ 0))
    calc
      2 * (3 * cyclicWeightedSumAux 3 f (fun _ => 3) f) =
          3 * (2 * cyclicWeightedSumAux 3 f (fun _ => 3) f) := by ring
      _ = 3 * (3 * ((3 : Int) ^ f - 1)) := by rw [haux]
      _ = 2 * (9 * (half : Int)) := by nlinarith [hhalfInt]
  have hconstant :
      (fun i : ZMod f =>
        ((Profile.niveauOne (Set.univ : Set (ZMod f))).indicator i : Int) *
          (sigma.u i : Int)) = fun _ => 3 := by
    funext i
    simp [Profile.indicator, Profile.Contains, Profile.set, hu i]
  rw [← translationExponent_niveauOne_indicator hf sigma Set.univ]
  rw [hconstant]
  rw [← manuscriptCyclicWeightedSum_cast hf]
  rw [hweighted]
  change ((9 * (half : Int) : Int) : ZMod (3 ^ f - 1)) =
    ((half : Nat) : ZMod (3 ^ f - 1))
  have hmultiple : ((3 ^ f - 1 : Nat) : Int) ∣
      9 * (half : Int) - (half : Int) := by
    have hone : 1 ≤ 3 ^ f := one_le_pow₀ (by omega)
    use 4
    rw [Int.natCast_sub hone, Int.natCast_pow]
    norm_num
    rw [← hhalfInt]
    ring
  have hhalfCast :
      ((half : Nat) : ZMod (3 ^ f - 1)) =
        ((half : Int) : ZMod (3 ^ f - 1)) := by norm_cast
  rw [hhalfCast]
  apply sub_eq_zero.mp
  rw [← Int.cast_sub]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hmultiple

/-- The exceptional half-period class is its own negative modulo `3^f - 1`. -/
theorem threePowerHalf_neg (f : Nat) :
    -(((3 ^ f - 1) / 2 : Nat) : ZMod (3 ^ f - 1)) =
      (((3 ^ f - 1) / 2 : Nat) : ZMod (3 ^ f - 1)) := by
  let half : Nat := (3 ^ f - 1) / 2
  have hhalfNat : 2 * half = 3 ^ f - 1 := threePowerHalf_double f
  have hcast := congrArg (fun n : Nat => (n : ZMod (3 ^ f - 1))) hhalfNat
  have hsum :
      ((half : Nat) : ZMod (3 ^ f - 1)) + (half : Nat) = 0 := by
    calc
      ((half : Nat) : ZMod (3 ^ f - 1)) + (half : Nat) =
          ((2 * half : Nat) : ZMod (3 ^ f - 1)) := by push_cast; ring
      _ = ((3 ^ f - 1 : Nat) : ZMod (3 ^ f - 1)) := hcast
      _ = 0 := ZMod.natCast_self (3 ^ f - 1)
  exact neg_eq_of_add_eq_zero_left hsum

/-- In the niveau-one exceptional alternative, ordered exponent equality
forces the determinant twist to be exactly `(3^f - 1) / 2`, independently of
which of the two profiles is full. -/
theorem niveauOneExceptionalDeterminantTwist {f : Nat} (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight 3 f) (J J' : Set (ZMod f))
    (hu : ∀ k, sigma.u k = 3) (hu' : ∀ k, sigma'.u k = 3)
    (hprofiles : ((∀ k, k ∈ J) ∧ ∀ k, k ∉ J') ∨
      ((∀ k, k ∉ J) ∧ ∀ k, k ∈ J'))
    (hExp : profileCharacterExponents hf sigma (.niveauOne J) =
      profileCharacterExponents hf sigma' (.niveauOne J')) :
    sigma'.t - sigma.t =
      (((3 ^ f - 1) / 2 : Nat) : ZMod (3 ^ f - 1)) := by
  have hcongr := niveauOneProfileSum_congr_left hf sigma sigma' J J' hExp
  rcases hprofiles with hprofiles | hprofiles
  · have hJ : J = Set.univ := Set.eq_univ_of_forall hprofiles.1
    have hJ' : J' = ∅ := by
      ext k
      simp [hprofiles.2 k]
    rw [hJ, hJ', niveauOneProfileSum_all_three_univ f hf sigma hu] at hcongr
    simpa [niveauOneProfileSum] using hcongr.symm
  · have hJ : J = ∅ := by
      ext k
      simp [hprofiles.1 k]
    have hJ' : J' = Set.univ := Set.eq_univ_of_forall hprofiles.2
    rw [hJ, hJ', niveauOneProfileSum_all_three_univ f hf sigma' hu'] at hcongr
    have hcongr' :
        0 = (sigma'.t - sigma.t) +
          (((3 ^ f - 1) / 2 : Nat) : ZMod (3 ^ f - 1)) := by
      simpa [niveauOneProfileSum] using hcongr
    have hdiff : sigma'.t - sigma.t =
        -(((3 ^ f - 1) / 2 : Nat) : ZMod (3 ^ f - 1)) :=
      eq_neg_of_add_eq_zero_left hcongr'.symm
    rw [hdiff, threePowerHalf_neg]

/-- Equality of actual ordered characters implies the same exceptional
determinant-twist conclusion. -/
-- KLSposet.niveauOneExceptionalDeterminantTwist_of_pair_eq formalizes \label{lem:carry-equation} in poset.tex.
theorem niveauOneExceptionalDeterminantTwist_of_pair_eq {f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem 3 f I A)
    (sigma sigma' : PhantomWeight 3 f) (J J' : Set (ZMod f))
    (hu : ∀ k, sigma.u k = 3) (hu' : ∀ k, sigma'.u k = 3)
    (hprofiles : ((∀ k, k ∈ J) ∧ ∀ k, k ∉ J') ∨
      ((∀ k, k ∉ J) ∧ ∀ k, k ∈ J'))
    (h : profileCharacterPair (by omega) hf chars sigma (.niveauOne J) =
      profileCharacterPair (by omega) hf chars sigma' (.niveauOne J')) :
    sigma'.t - sigma.t =
      (((3 ^ f - 1) / 2 : Nat) : ZMod (3 ^ f - 1)) := by
  apply niveauOneExceptionalDeterminantTwist hf sigma sigma' J J' hu hu' hprofiles
  exact niveauOneProfileCharacterExponents_eq_of_pair_eq (by omega) hf chars
    sigma sigma' J J' h

/-- Periodic extension carries the weighted residue through the canonical
`q + 1` lift from niveau one to niveau two. -/
theorem translationExponent_periodicExtend {p f : Nat}
    (hp : 2 ≤ p) (hf : 2 ≤ f) (y : ZMod f → Int) :
    translationExponent p (2 * f) (by omega) (periodicExtend hf y) =
      liftQPlusOne p f (translationExponent p f hf y) := by
  let m := manuscriptCyclicWeightedSum p f y
  let r := translationExponent p f hf y
  have hcast : (m : ZMod (p ^ f - 1)) = r := by
    exact manuscriptCyclicWeightedSum_cast hf y
  have hvalcast : ((r.val : Nat) : ZMod (p ^ f - 1)) = r := by
    letI : NeZero (p ^ f - 1) := ⟨by
      have := one_lt_pow₀ (by omega : 1 < p) (by omega : f ≠ 0)
      omega⟩
    exact ZMod.natCast_zmod_val r
  have hsmallCast : ((m - (r.val : Int) : Int) : ZMod (p ^ f - 1)) = 0 := by
    push_cast
    rw [hcast, hvalcast]
    simp
  have hsmallNat :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (m - (r.val : Int)) (p ^ f - 1)).mp hsmallCast
  have hsmall : ((p : Int) ^ f - 1) ∣ m - (r.val : Int) := by
    have hmodcast : ((p ^ f - 1 : Nat) : Int) = (p : Int) ^ f - 1 := by
      rw [Int.natCast_sub (one_le_pow₀ (by omega : 1 ≤ p)),
        Int.natCast_pow, Int.natCast_one]
    rw [← hmodcast]
    exact hsmallNat
  rcases hsmall with ⟨c, hc⟩
  rw [← manuscriptCyclicWeightedSum_cast (by omega) (periodicExtend hf y)]
  rw [manuscriptCyclicWeightedSum_periodicExtend]
  change (((p : Int) ^ f + 1) * m : Int) =
    (((p ^ f + 1) * r.val : Nat) : ZMod (p ^ (2 * f) - 1))
  apply sub_eq_zero.mp
  have hncast :
      (((p ^ f + 1) * r.val : Nat) : ZMod (p ^ (2 * f) - 1)) =
        ((((p ^ f + 1) * r.val : Nat) : Int) : ZMod (p ^ (2 * f) - 1)) := by
    norm_cast
  rw [hncast]
  rw [← Int.cast_sub]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd
    (((p : Int) ^ f + 1) * m -
      (((p ^ f + 1) * r.val : Nat) : Int)) (p ^ (2 * f) - 1)).mpr
  refine ⟨c, ?_⟩
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_pow,
    Int.natCast_one]
  have hmodcast2 : ((p ^ (2 * f) - 1 : Nat) : Int) =
      (p : Int) ^ (2 * f) - 1 := by
    rw [Int.natCast_sub (one_le_pow₀ (by omega : 1 ≤ p)),
      Int.natCast_pow, Int.natCast_one]
  rw [hmodcast2]
  calc
    ((p : Int) ^ f + 1) * m - ((p : Int) ^ f + 1) * (r.val : Int) =
        ((p : Int) ^ f + 1) * (m - (r.val : Int)) := by ring
    _ = ((p : Int) ^ f + 1) * (((p : Int) ^ f - 1) * c) := by rw [hc]
    _ = ((p : Int) ^ (2 * f) - 1) * c := by
      rw [show 2 * f = f + f by omega, pow_add]
      ring

/-- A residue class is realized as the weighted residue of a vector supported
at the zero index. -/
def residueRepresentative {p f : Nat} (a : ZMod (p ^ f - 1)) :
    ZMod f → Int := fun i ↦ if i = 0 then (a.val : Int) else 0

/-- The zero-supported representative has its prescribed weighted residue. -/
theorem translationExponent_residueRepresentative {p f : Nat}
    (hp : 2 ≤ p) (hf : 2 ≤ f) (a : ZMod (p ^ f - 1)) :
    translationExponent p f hf (residueRepresentative a) = a := by
  letI : NeZero f := ⟨by omega⟩
  letI : NeZero (p ^ f - 1) := ⟨by
    have := one_lt_pow₀ (by omega : 1 < p) (by omega : f ≠ 0)
    omega⟩
  classical
  rw [translationExponent]
  rw [Finset.sum_eq_single 0]
  · simp [residueRepresentative, inversePower_zero p f (by omega) hf]
  · intro i _ hi
    simp [residueRepresentative, hi]
  · simp

/-- The `q + 1` exponent lift is additive. -/
theorem liftQPlusOne_add {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f)
    (a b : ZMod (p ^ f - 1)) :
    liftQPlusOne p f (a + b) = liftQPlusOne p f a + liftQPlusOne p f b := by
  let y := residueRepresentative a
  let z := residueRepresentative b
  calc
    liftQPlusOne p f (a + b) =
        liftQPlusOne p f (translationExponent p f hf (y + z)) := by
          rw [translationExponent_add,
            translationExponent_residueRepresentative hp hf a,
            translationExponent_residueRepresentative hp hf b]
    _ = translationExponent p (2 * f) (by omega)
          (periodicExtend hf (y + z)) := by
            rw [translationExponent_periodicExtend hp hf]
    _ = translationExponent p (2 * f) (by omega)
          (periodicExtend hf y + periodicExtend hf z) := by rfl
    _ = translationExponent p (2 * f) (by omega) (periodicExtend hf y) +
          translationExponent p (2 * f) (by omega) (periodicExtend hf z) := by
            rw [translationExponent_add]
    _ = liftQPlusOne p f a + liftQPlusOne p f b := by
      rw [translationExponent_periodicExtend hp hf,
        translationExponent_periodicExtend hp hf,
        translationExponent_residueRepresentative hp hf a,
        translationExponent_residueRepresentative hp hf b]

/-- The `q + 1` exponent lift commutes with negation. -/
theorem liftQPlusOne_neg {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f)
    (a : ZMod (p ^ f - 1)) :
    liftQPlusOne p f (-a) = -liftQPlusOne p f a := by
  have hadd := liftQPlusOne_add hp hf a (-a)
  rw [add_neg_cancel, show liftQPlusOne p f 0 = 0 by simp [liftQPlusOne]] at hadd
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm]
  exact hadd.symm

/-- The `q + 1` exponent lift commutes with subtraction. -/
theorem liftQPlusOne_sub {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f)
    (a b : ZMod (p ^ f - 1)) :
    liftQPlusOne p f (a - b) = liftQPlusOne p f a - liftQPlusOne p f b := by
  rw [sub_eq_add_neg, liftQPlusOne_add hp hf,
    liftQPlusOne_neg hp hf, sub_eq_add_neg]

/-- The cross-niveau half-difference lies in the doubled cyclic carry lattice
when both profiles represent the same ordered exponent pair. -/
theorem translationExponent_crossNiveauCarryHalfDifference_eq_zero
    {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight p f)
    (J J' : Set (ZMod f)) (K K' : Set (ZMod (2 * f)))
    (hK : ∀ i, i ∈ K ↔ i + f ∉ K) (hK' : ∀ i, i ∈ K' ↔ i + f ∉ K')
    (hExpJ : profileCharacterExponents hf sigma (.niveauOne J) =
      profileCharacterExponents hf sigma' (.niveauOne J'))
    (hExpK : profileCharacterExponents hf sigma (.niveauTwo K hK) =
      profileCharacterExponents hf sigma' (.niveauTwo K' hK')) :
    translationExponent p (2 * f) (by omega)
      (crossNiveauCarryHalfDifference hf sigma sigma' J J' K K' hK hK') = 0 := by
  have hleftJ := niveauOneProfileSum_congr_left hf sigma sigma' J J' hExpJ
  have hleftK := niveauTwoProfileSum_congr_left hf sigma sigma' K K' hK hK' hExpK
  have hfun :
      crossNiveauCarryHalfDifference hf sigma sigma' J J' K K' hK hK' =
        fun i ↦
          (((Profile.niveauTwo K' hK').indicator i : Int) *
              (sigma'.periodicU hf i : Int) -
            periodicExtend hf (fun j ↦
              ((Profile.niveauOne J').indicator j : Int) * (sigma'.u j : Int)) i) -
          (((Profile.niveauTwo K hK).indicator i : Int) *
              (sigma.periodicU hf i : Int) -
            periodicExtend hf (fun j ↦
              ((Profile.niveauOne J).indicator j : Int) * (sigma.u j : Int)) i) := by
    funext i
    simp only [crossNiveauCarryHalfDifference, periodicExtend,
      PhantomWeight.periodicU]
    ring
  rw [hfun]
  calc
    translationExponent p (2 * f) (by omega) (fun i ↦
          (((Profile.niveauTwo K' hK').indicator i : Int) *
              (sigma'.periodicU hf i : Int) -
            periodicExtend hf (fun j ↦
              ((Profile.niveauOne J').indicator j : Int) * (sigma'.u j : Int)) i) -
          (((Profile.niveauTwo K hK).indicator i : Int) *
              (sigma.periodicU hf i : Int) -
            periodicExtend hf (fun j ↦
              ((Profile.niveauOne J).indicator j : Int) * (sigma.u j : Int)) i)) =
        (translationExponent p (2 * f) (by omega) (fun i ↦
            ((Profile.niveauTwo K' hK').indicator i : Int) *
              (sigma'.periodicU hf i : Int)) -
          translationExponent p (2 * f) (by omega)
            (periodicExtend hf (fun j ↦
              ((Profile.niveauOne J').indicator j : Int) * (sigma'.u j : Int)))) -
        (translationExponent p (2 * f) (by omega) (fun i ↦
            ((Profile.niveauTwo K hK).indicator i : Int) *
              (sigma.periodicU hf i : Int)) -
          translationExponent p (2 * f) (by omega)
            (periodicExtend hf (fun j ↦
              ((Profile.niveauOne J).indicator j : Int) * (sigma.u j : Int)))) := by
      simp only [translationExponent, Int.cast_sub, sub_mul,
        Finset.sum_sub_distrib]
    _ = (niveauTwoProfileSum hf sigma' K' -
          liftQPlusOne p f (niveauOneProfileSum hf sigma' J')) -
        (niveauTwoProfileSum hf sigma K -
          liftQPlusOne p f (niveauOneProfileSum hf sigma J)) := by
      rw [translationExponent_niveauTwo_indicator,
        translationExponent_periodicExtend hp hf,
        translationExponent_niveauOne_indicator,
        translationExponent_niveauTwo_indicator,
        translationExponent_periodicExtend hp hf,
        translationExponent_niveauOne_indicator]
    _ = 0 := by
      rw [hleftJ, hleftK, liftQPlusOne_add hp hf,
        liftQPlusOne_sub hp hf]
      ring

/-- The manuscript's integer divisibility condition is equivalent to the
vanishing of its weighted residue. -/
theorem manuscriptWeightedSum_dvd_iff_translationExponent {p n : Nat}
    (hp : 1 ≤ p) (hn : 2 ≤ n) (y : ZMod n → Int) :
    ((p : Int) ^ n - 1) ∣ manuscriptCyclicWeightedSum p n y ↔
      translationExponent p n hn y = 0 := by
  rw [← manuscriptCyclicWeightedSum_cast hn]
  have hchar :=
    (CharP.intCast_eq_zero_iff (ZMod (p ^ n - 1)) (p ^ n - 1)
      (manuscriptCyclicWeightedSum p n y)).symm
  simpa [Int.natCast_sub (one_le_pow₀ hp), Int.natCast_pow] using hchar

/-- The displayed and normalized weighted sums have the same divisibility by
`p^n - 1`, since `p` is coprime to `p^n - 1`. -/
theorem manuscriptWeightedSum_dvd_iff {p n : Nat} (hn : 1 ≤ n)
    (y : ZMod n → Int) :
    ((p : Int) ^ n - 1) ∣ manuscriptCyclicWeightedSum p n y ↔
      ((p : Int) ^ n - 1) ∣ cyclicWeightedSum p n y := by
  have hcoprime : IsCoprime ((p : Int) ^ n - 1) (p : Int) := by
    refine ⟨(-1 : Int), (p : Int) ^ (n - 1), ?_⟩
    rw [show n = (n - 1) + 1 by omega, pow_succ]
    rw [show n - 1 + 1 - 1 = n - 1 by omega]
    ring
  constructor
  · intro h
    exact hcoprime.dvd_of_dvd_mul_left h
  · rintro ⟨c, hc⟩
    refine ⟨(p : Int) * c, ?_⟩
    simp only [manuscriptCyclicWeightedSum, hc]
    ring

/-- Successive values obtained by solving the carry recurrence from an
initial value at the predecessor of index zero. -/
def carrySolutionAux (p n : Nat) (y : ZMod n → Int) (c : Int) : Nat → Int
  | 0 => c
  | k + 1 => (p : Int) * carrySolutionAux p n y c k - y k

/-- The weighted sum and the recursively constructed carry telescope. -/
theorem carrySolutionAux_add_weightedSumAux (p n : Nat) (y : ZMod n → Int)
    (c : Int) (k : Nat) :
    carrySolutionAux p n y c k + cyclicWeightedSumAux p n y k =
      (p : Int) ^ k * c := by
  induction k with
  | zero => simp [carrySolutionAux, cyclicWeightedSumAux]
  | succ k ih =>
      simp only [carrySolutionAux, cyclicWeightedSumAux]
      calc
        (p : Int) * carrySolutionAux p n y c k - y k +
              ((p : Int) * cyclicWeightedSumAux p n y k + y k) =
            (p : Int) *
              (carrySolutionAux p n y c k + cyclicWeightedSumAux p n y k) := by ring
        _ = (p : Int) * ((p : Int) ^ k * c) := by rw [ih]
        _ = (p : Int) ^ (k + 1) * c := by rw [pow_succ]; ring

/-- Divisibility of the cyclic weighted sum by `p^n - 1` produces an
integral cyclic solution of the carry equation. -/
theorem carryEquation_exists_of_weightedSum_dvd {p n : Nat} (hn : 1 ≤ n)
    {y : ZMod n → Int}
    (hdiv : ((p : Int) ^ n - 1) ∣ cyclicWeightedSum p n y) :
    ∃ x : ZMod n → Int, CarryEquation p y x := by
  letI : NeZero n := ⟨by omega⟩
  rcases hdiv with ⟨c, hc⟩
  let a : Nat → Int := carrySolutionAux p n y c
  have hclosed : a n = c := by
    have htel := carrySolutionAux_add_weightedSumAux p n y c n
    change a n + cyclicWeightedSum p n y = (p : Int) ^ n * c at htel
    rw [hc] at htel
    nlinarith
  refine ⟨fun i => a (i.val + 1), ?_⟩
  intro i
  have hpred : a ((i - 1).val + 1) = a i.val := by
    by_cases hi : i = 0
    · subst i
      have hindex : (((0 : ZMod n) - 1).val + 1) = n := by
        rw [zero_sub]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
        simp [ZMod.val_neg_one]
      rw [hindex, hclosed]
      simp [a, carrySolutionAux]
    · have hival : 0 < i.val := ZMod.val_pos.mpr hi
      have hnlarge : 1 < n := by
        have := i.val_lt
        omega
      letI : Fact (1 < n) := ⟨hnlarge⟩
      have hone : (1 : ZMod n).val = 1 := ZMod.val_one n
      have hindex : (i - 1).val + 1 = i.val := by
        rw [ZMod.val_sub (by rw [hone]; omega), hone]
        omega
      rw [hindex]
  have hrec : a (i.val + 1) = (p : Int) * a i.val - y i := by
    change carrySolutionAux p n y c (i.val + 1) =
      (p : Int) * carrySolutionAux p n y c i.val - y i
    rw [carrySolutionAux, ZMod.natCast_zmod_val]
  change y i = (p : Int) * a ((i - 1).val + 1) - a (i.val + 1)
  rw [hpred, hrec]
  ring

/-- The manuscript's displayed weighted congruence produces an integral
cyclic carry solution. -/
theorem carryEquation_exists_of_manuscriptWeightedSum_dvd {p n : Nat} (hn : 1 ≤ n)
    {y : ZMod n → Int}
    (hdiv : ((p : Int) ^ n - 1) ∣ manuscriptCyclicWeightedSum p n y) :
    ∃ x : ZMod n → Int, CarryEquation p y x :=
  carryEquation_exists_of_weightedSum_dvd hn
    ((manuscriptWeightedSum_dvd_iff hn y).mp hdiv)

/-- For `p > 1`, a cyclic carry equation has at most one integral solution. -/
theorem carryEquation_unique {p n : Nat} (hp : 2 ≤ p) (hn : 1 ≤ n)
    {y x x' : ZMod n → Int} (hx : CarryEquation p y x)
    (hx' : CarryEquation p y x') : x = x' := by
  funext i
  have hstep (j : ZMod n) :
      x j - x' j = (p : Int) * (x (j - 1) - x' (j - 1)) := by
    have hj := hx j
    have hj' := hx' j
    calc
      x j - x' j =
          ((p : Int) * x (j - 1) - y j) -
            ((p : Int) * x' (j - 1) - y j) := by
              congr 1 <;> linarith
      _ = (p : Int) * (x (j - 1) - x' (j - 1)) := by ring
  have hiterate : ∀ k : Nat,
      x i - x' i = (p : Int) ^ k *
        (x (i - (k : ZMod n)) - x' (i - (k : ZMod n))) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        calc
          x i - x' i = (p : Int) ^ k *
              (x (i - (k : ZMod n)) - x' (i - (k : ZMod n))) := ih
          _ = (p : Int) ^ k * ((p : Int) *
              (x (i - (k : ZMod n) - 1) -
                x' (i - (k : ZMod n) - 1))) := by
                  rw [hstep (i - (k : ZMod n))]
          _ = (p : Int) ^ (k + 1) *
              (x (i - ((k + 1 : Nat) : ZMod n)) -
                x' (i - ((k + 1 : Nat) : ZMod n))) := by
                  have hindex :
                      i - (k : ZMod n) - 1 =
                        i - ((k + 1 : Nat) : ZMod n) := by
                    push_cast
                    ring
                  rw [hindex, pow_succ]
                  ring
  have hcycle := hiterate n
  have hcycle' :
      x i - x' i = (p : Int) ^ n * (x i - x' i) := by
    simpa using hcycle
  have hpow : (1 : Int) < (p : Int) ^ n := by
    exact_mod_cast one_lt_pow₀ (by omega : 1 < p) (by omega : n ≠ 0)
  have hcoefficient : (p : Int) ^ n - 1 ≠ 0 := by omega
  have hzero : ((p : Int) ^ n - 1) * (x i - x' i) = 0 := by
    nlinarith [hcycle']
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hcoefficient)

/-- Under the manuscript's weighted congruence, the integral cyclic carry
solution exists uniquely. -/
theorem carryEquation_existsUnique {p n : Nat} (hp : 2 ≤ p) (hn : 1 ≤ n)
    {y : ZMod n → Int}
    (hdiv : ((p : Int) ^ n - 1) ∣ manuscriptCyclicWeightedSum p n y) :
    ∃! x : ZMod n → Int, CarryEquation p y x := by
  rcases carryEquation_exists_of_manuscriptWeightedSum_dvd hn hdiv with ⟨x, hx⟩
  refine ⟨x, hx, ?_⟩
  intro x' hx'
  exact carryEquation_unique hp hn hx' hx

/-- A zero weighted residue gives the unique integral cyclic carry directly. -/
theorem carryEquation_existsUnique_of_translationExponent_eq_zero {p n : Nat}
    (hp : 2 ≤ p) (hn : 2 ≤ n) {y : ZMod n → Int}
    (hzero : translationExponent p n hn y = 0) :
    ∃! x : ZMod n → Int, CarryEquation p y x :=
  carryEquation_existsUnique hp (by omega)
    ((manuscriptWeightedSum_dvd_iff_translationExponent (by omega) hn y).mpr hzero)

/-- Equality of niveau-one profile exponent pairs produces the manuscript's
unique integral cyclic carry. -/
theorem niveauOneCarryEquation_existsUnique {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight p f) (J J' : Set (ZMod f))
    (h : profileCharacterExponents hf sigma (.niveauOne J) =
      profileCharacterExponents hf sigma' (.niveauOne J')) :
    ∃! x : ZMod f → Int,
      CarryEquation p (niveauOneCarryInput sigma sigma' J J') x :=
  carryEquation_existsUnique_of_translationExponent_eq_zero hp hf
    (translationExponent_niveauOneCarryInput_eq_zero hf sigma sigma' J J' h)

/-- Equality of niveau-two profile exponent pairs produces the manuscript's
unique integral cyclic carry. -/
theorem niveauTwoCarryEquation_existsUnique {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight p f) (J J' : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) (hJ' : ∀ i, i ∈ J' ↔ i + f ∉ J')
    (h : profileCharacterExponents hf sigma (.niveauTwo J hJ) =
      profileCharacterExponents hf sigma' (.niveauTwo J' hJ')) :
    ∃! x : ZMod (2 * f) → Int,
      CarryEquation p (niveauTwoCarryInput hf sigma sigma' J J' hJ hJ') x :=
  carryEquation_existsUnique_of_translationExponent_eq_zero hp (by omega)
    (translationExponent_niveauTwoCarryInput_eq_zero hf sigma sigma' J J' hJ hJ' h)

/-- Equality of actual ordered niveau-one character pairs produces the
manuscript's unique integral cyclic carry. -/
-- KLSposet.niveauOneCarryEquation_existsUnique_of_pair_eq formalizes \label{lem:carry-equation} in poset.tex.
theorem niveauOneCarryEquation_existsUnique_of_pair_eq {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f) (J J' : Set (ZMod f))
    (h : profileCharacterPair hp hf chars sigma (.niveauOne J) =
      profileCharacterPair hp hf chars sigma' (.niveauOne J')) :
    ∃! x : ZMod f → Int,
      CarryEquation p (niveauOneCarryInput sigma sigma' J J') x :=
  niveauOneCarryEquation_existsUnique hp hf sigma sigma' J J'
    (niveauOneProfileCharacterExponents_eq_of_pair_eq hp hf chars
      sigma sigma' J J' h)

/-- Equality of actual ordered niveau-two character pairs produces the
manuscript's unique integral cyclic carry. -/
-- KLSposet.niveauTwoCarryEquation_existsUnique_of_pair_eq formalizes \label{lem:carry-equation} in poset.tex.
theorem niveauTwoCarryEquation_existsUnique_of_pair_eq {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f) (J J' : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) (hJ' : ∀ i, i ∈ J' ↔ i + f ∉ J')
    (h : profileCharacterPair hp hf chars sigma (.niveauTwo J hJ) =
      profileCharacterPair hp hf chars sigma' (.niveauTwo J' hJ')) :
    ∃! x : ZMod (2 * f) → Int,
      CarryEquation p (niveauTwoCarryInput hf sigma sigma' J J' hJ hJ') x :=
  niveauTwoCarryEquation_existsUnique hp hf sigma sigma' J J' hJ hJ'
    (niveauTwoProfileCharacterExponents_eq_of_pair_eq hp hf chars
      sigma sigma' J J' hJ hJ' h)

/-- If two carry inputs differ by twice a vector satisfying the weighted
congruence, then their carry solutions have the same parity at every index. -/
theorem carryEquation_difference_even {p n : Nat} (hp : 2 ≤ p) (hn : 1 ≤ n)
    {y y' x x' z : ZMod n → Int} (hx : CarryEquation p y x)
    (hx' : CarryEquation p y' x') (hy : ∀ i, y i - y' i = 2 * z i)
    (hz : ((p : Int) ^ n - 1) ∣ manuscriptCyclicWeightedSum p n z) :
    ∀ i, Even (x i - x' i) := by
  rcases carryEquation_exists_of_manuscriptWeightedSum_dvd hn hz with ⟨w, hw⟩
  have hdiff : CarryEquation p (fun i => y i - y' i) (fun i => x i - x' i) := by
    intro i
    calc
      y i - y' i =
          ((p : Int) * x (i - 1) - x i) -
            ((p : Int) * x' (i - 1) - x' i) := by rw [hx i, hx' i]
      _ = (p : Int) * (x (i - 1) - x' (i - 1)) - (x i - x' i) := by ring
  have hdouble : CarryEquation p (fun i => y i - y' i) (fun i => 2 * w i) := by
    intro i
    change y i - y' i = (p : Int) * (2 * w (i - 1)) - 2 * w i
    rw [hy i, hw i]
    ring
  have heq : (fun i => x i - x' i) = (fun i => 2 * w i) :=
    carryEquation_unique hp hn hdiff hdouble
  intro i
  change ∃ k : Int, x i - x' i = k + k
  refine ⟨w i, ?_⟩
  have hi := congrFun heq i
  linarith

/-- For two niveau-one witnesses of the same ordered character-exponent
equality, the resulting cyclic carries have profile-independent parity. -/
theorem niveauOneCarryEquation_sameParity {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight p f) (J J' K K' : Set (ZMod f))
    (hJ : profileCharacterExponents hf sigma (.niveauOne J) =
      profileCharacterExponents hf sigma' (.niveauOne J'))
    (hK : profileCharacterExponents hf sigma (.niveauOne K) =
      profileCharacterExponents hf sigma' (.niveauOne K'))
    {x x' : ZMod f → Int}
    (hx : CarryEquation p (niveauOneCarryInput sigma sigma' J J') x)
    (hx' : CarryEquation p (niveauOneCarryInput sigma sigma' K K') x') :
    ∀ i, Even (x i - x' i) := by
  apply carryEquation_difference_even hp (by omega) hx hx'
    (niveauOneCarryInput_sub_eq_two_mul_halfDifference sigma sigma' J J' K K')
  apply (manuscriptWeightedSum_dvd_iff_translationExponent (by omega) hf
    (niveauOneCarryHalfDifference sigma sigma' J J' K K')).mpr
  exact translationExponent_niveauOneCarryHalfDifference_eq_zero hf
    sigma sigma' J J' K K' hJ hK

/-- For two niveau-two witnesses of the same ordered character-exponent
equality, the resulting anti-periodic carries have profile-independent parity. -/
theorem niveauTwoCarryEquation_sameParity {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight p f)
    (J J' K K' : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) (hJ' : ∀ i, i ∈ J' ↔ i + f ∉ J')
    (hK : ∀ i, i ∈ K ↔ i + f ∉ K) (hK' : ∀ i, i ∈ K' ↔ i + f ∉ K')
    (hExpJ : profileCharacterExponents hf sigma (.niveauTwo J hJ) =
      profileCharacterExponents hf sigma' (.niveauTwo J' hJ'))
    (hExpK : profileCharacterExponents hf sigma (.niveauTwo K hK) =
      profileCharacterExponents hf sigma' (.niveauTwo K' hK'))
    {x x' : ZMod (2 * f) → Int}
    (hx : CarryEquation p (niveauTwoCarryInput hf sigma sigma' J J' hJ hJ') x)
    (hx' : CarryEquation p (niveauTwoCarryInput hf sigma sigma' K K' hK hK') x') :
    ∀ i, Even (x i - x' i) := by
  apply carryEquation_difference_even hp (by omega) hx hx'
    (niveauTwoCarryInput_sub_eq_two_mul_halfDifference hf
      sigma sigma' J J' K K' hJ hJ' hK hK')
  apply (manuscriptWeightedSum_dvd_iff_translationExponent (by omega) (by omega)
    (niveauTwoCarryHalfDifference hf sigma sigma' J J' K K' hJ hJ' hK hK')).mpr
  exact translationExponent_niveauTwoCarryHalfDifference_eq_zero hf
    sigma sigma' J J' K K' hJ hJ' hK hK' hExpJ hExpK

/-- For two niveau-one witnesses of actual ordered character equality, the
resulting cyclic carries have profile-independent parity. -/
-- KLSposet.niveauOneCarryEquation_sameParity_of_pair_eq formalizes \label{lem:carry-equation} in poset.tex.
theorem niveauOneCarryEquation_sameParity_of_pair_eq {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f) (J J' K K' : Set (ZMod f))
    (hJ : profileCharacterPair hp hf chars sigma (.niveauOne J) =
      profileCharacterPair hp hf chars sigma' (.niveauOne J'))
    (hK : profileCharacterPair hp hf chars sigma (.niveauOne K) =
      profileCharacterPair hp hf chars sigma' (.niveauOne K'))
    {x x' : ZMod f → Int}
    (hx : CarryEquation p (niveauOneCarryInput sigma sigma' J J') x)
    (hx' : CarryEquation p (niveauOneCarryInput sigma sigma' K K') x') :
    ∀ i, Even (x i - x' i) := by
  apply niveauOneCarryEquation_sameParity hp hf sigma sigma' J J' K K'
  · exact niveauOneProfileCharacterExponents_eq_of_pair_eq hp hf chars
      sigma sigma' J J' hJ
  · exact niveauOneProfileCharacterExponents_eq_of_pair_eq hp hf chars
      sigma sigma' K K' hK
  · exact hx
  · exact hx'

/-- For two niveau-two witnesses of actual ordered character equality, the
resulting anti-periodic carries have profile-independent parity. -/
-- KLSposet.niveauTwoCarryEquation_sameParity_of_pair_eq formalizes \label{lem:carry-equation} in poset.tex.
theorem niveauTwoCarryEquation_sameParity_of_pair_eq {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f)
    (J J' K K' : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) (hJ' : ∀ i, i ∈ J' ↔ i + f ∉ J')
    (hK : ∀ i, i ∈ K ↔ i + f ∉ K) (hK' : ∀ i, i ∈ K' ↔ i + f ∉ K')
    (hPairJ : profileCharacterPair hp hf chars sigma (.niveauTwo J hJ) =
      profileCharacterPair hp hf chars sigma' (.niveauTwo J' hJ'))
    (hPairK : profileCharacterPair hp hf chars sigma (.niveauTwo K hK) =
      profileCharacterPair hp hf chars sigma' (.niveauTwo K' hK'))
    {x x' : ZMod (2 * f) → Int}
    (hx : CarryEquation p (niveauTwoCarryInput hf sigma sigma' J J' hJ hJ') x)
    (hx' : CarryEquation p (niveauTwoCarryInput hf sigma sigma' K K' hK hK') x') :
    ∀ i, Even (x i - x' i) := by
  apply niveauTwoCarryEquation_sameParity hp hf sigma sigma'
    J J' K K' hJ hJ' hK hK'
  · exact niveauTwoProfileCharacterExponents_eq_of_pair_eq hp hf chars
      sigma sigma' J J' hJ hJ' hPairJ
  · exact niveauTwoProfileCharacterExponents_eq_of_pair_eq hp hf chars
      sigma sigma' K K' hK hK' hPairK
  · exact hx
  · exact hx'

/-- A niveau-one carry, periodically extended to the doubled cycle, has the
same coordinatewise parity as a niveau-two carry for the same ordered
character-exponent pair. -/
theorem crossNiveauCarryEquation_sameParity {p f : Nat}
    (hp : 2 ≤ p) (hf : 2 ≤ f) (sigma sigma' : PhantomWeight p f)
    (J J' : Set (ZMod f)) (K K' : Set (ZMod (2 * f)))
    (hK : ∀ i, i ∈ K ↔ i + f ∉ K) (hK' : ∀ i, i ∈ K' ↔ i + f ∉ K')
    (hExpJ : profileCharacterExponents hf sigma (.niveauOne J) =
      profileCharacterExponents hf sigma' (.niveauOne J'))
    (hExpK : profileCharacterExponents hf sigma (.niveauTwo K hK) =
      profileCharacterExponents hf sigma' (.niveauTwo K' hK'))
    {x : ZMod f → Int} {x' : ZMod (2 * f) → Int}
    (hx : CarryEquation p (niveauOneCarryInput sigma sigma' J J') x)
    (hx' : CarryEquation p (niveauTwoCarryInput hf sigma sigma' K K' hK hK') x') :
    ∀ i, Even (x (periodicIndex hf i) - x' i) := by
  apply carryEquation_difference_even hp (by omega)
    (carryEquation_periodicExtend hf hx) hx'
    (crossNiveauCarryInput_sub_eq_two_mul_halfDifference
      hf sigma sigma' J J' K K' hK hK')
  apply (manuscriptWeightedSum_dvd_iff_translationExponent (by omega) (by omega)
    (crossNiveauCarryHalfDifference hf sigma sigma' J J' K K' hK hK')).mpr
  exact translationExponent_crossNiveauCarryHalfDifference_eq_zero
    hp hf sigma sigma' J J' K K' hK hK' hExpJ hExpK

/-- The cross-niveau carry-parity conclusion follows directly from equality
of actual ordered character pairs. -/
-- KLSposet.crossNiveauCarryEquation_sameParity_of_pair_eq formalizes \label{lem:carry-equation} in poset.tex.
theorem crossNiveauCarryEquation_sameParity_of_pair_eq {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f)
    (J J' : Set (ZMod f)) (K K' : Set (ZMod (2 * f)))
    (hK : ∀ i, i ∈ K ↔ i + f ∉ K) (hK' : ∀ i, i ∈ K' ↔ i + f ∉ K')
    (hPairJ : profileCharacterPair hp hf chars sigma (.niveauOne J) =
      profileCharacterPair hp hf chars sigma' (.niveauOne J'))
    (hPairK : profileCharacterPair hp hf chars sigma (.niveauTwo K hK) =
      profileCharacterPair hp hf chars sigma' (.niveauTwo K' hK'))
    {x : ZMod f → Int} {x' : ZMod (2 * f) → Int}
    (hx : CarryEquation p (niveauOneCarryInput sigma sigma' J J') x)
    (hx' : CarryEquation p (niveauTwoCarryInput hf sigma sigma' K K' hK hK') x') :
    ∀ i, Even (x (periodicIndex hf i) - x' i) := by
  apply crossNiveauCarryEquation_sameParity hp hf sigma sigma'
    J J' K K' hK hK'
  · exact niveauOneProfileCharacterExponents_eq_of_pair_eq hp hf chars
      sigma sigma' J J' hPairJ
  · exact niveauTwoProfileCharacterExponents_eq_of_pair_eq hp hf chars
      sigma sigma' K K' hK hK' hPairK
  · exact hx
  · exact hx'

/-- In niveau two, anti-periodicity of the equation's left side forces the
same anti-periodicity for its unique carry solution. -/
theorem carryEquation_antiPeriodic {p f : Nat} (hp : 2 ≤ p) (hf : 1 ≤ f)
    {y x : ZMod (2 * f) → Int} (hy : ∀ i, y (i + f) = -y i)
    (hx : CarryEquation p y x) : ∀ i, x (i + f) = -x i := by
  let x' : ZMod (2 * f) → Int := fun i => -x (i + f)
  have hx' : CarryEquation p y x' := by
    intro i
    change y i = (p : Int) * (-x (i - 1 + f)) - (-x (i + f))
    have hindex : i - 1 + f = i + f - 1 := by ring
    calc
      y i = -y (i + f) := by linarith [hy i]
      _ = -((p : Int) * x (i + f - 1) - x (i + f)) := by rw [hx]
      _ = (p : Int) * (-x (i - 1 + f)) - (-x (i + f)) := by
        rw [hindex]
        ring
  have heq : x = x' :=
    carryEquation_unique hp (by omega) hx hx'
  intro i
  have hi := congrFun heq i
  change x i = -x (i + f) at hi
  linarith

/-- Every niveau-two carry attached to complementary profiles satisfies the
manuscript's half-period symmetry. -/
-- KLSposet.niveauTwoCarryEquation_antiPeriodic formalizes \label{lem:carry-equation} in poset.tex.
theorem niveauTwoCarryEquation_antiPeriodic {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight p f)
    (J J' : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) (hJ' : ∀ i, i ∈ J' ↔ i + f ∉ J')
    {x : ZMod (2 * f) → Int}
    (hx : CarryEquation p (niveauTwoCarryInput hf sigma sigma' J J' hJ hJ') x) :
    ∀ i, x (i + f) = -x i :=
  carryEquation_antiPeriodic hp (by omega)
    (niveauTwoCarryInput_antiPeriodic hf sigma sigma' J J' hJ hJ') hx

/-- At an index where a carry solution has maximal absolute value, the
manuscript's input bound forces that absolute value to be at most two. -/
theorem carryEquation_abs_at_max_le_two {p n : Nat} (hp : 4 ≤ p)
    {y x : ZMod n → Int} (hy : ∀ i, |y i| ≤ 2 * (p : Int))
    (hx : CarryEquation p y x) (i : ZMod n)
    (hmax : ∀ j, |x j| ≤ |x i|) : |x i| ≤ 2 := by
  have hrec := hx (i + 1)
  have hindex : i + 1 - 1 = i := by ring
  rw [hindex] at hrec
  have hpnonneg : (0 : Int) ≤ (p : Int) := Int.natCast_nonneg p
  have hbound : (p : Int) * |x i| ≤ 2 * (p : Int) + |x i| := by
    calc
      (p : Int) * |x i| = |(p : Int)| * |x i| := by
        rw [abs_of_nonneg hpnonneg]
      _ = |(p : Int) * x i| := (abs_mul _ _).symm
      _ = |y (i + 1) + x (i + 1)| := by
        congr 1
        linarith
      _ ≤ |y (i + 1)| + |x (i + 1)| := abs_add_le _ _
      _ ≤ 2 * (p : Int) + |x i| :=
        add_le_add (hy (i + 1)) (hmax (i + 1))
  by_contra hnot
  have hlarge : (3 : Int) ≤ |x i| := by omega
  have hpcast : (4 : Int) ≤ (p : Int) := by exact_mod_cast hp
  nlinarith [abs_nonneg (x i)]

/-- For `p > 3`, a cyclic carry solution whose input is bounded by `2p`
has every coordinate in the interval `[-2, 2]`. -/
theorem carryEquation_abs_le_two {p n : Nat} (hp : 4 ≤ p) (hn : 1 ≤ n)
    {y x : ZMod n → Int} (hy : ∀ i, |y i| ≤ 2 * (p : Int))
    (hx : CarryEquation p y x) : ∀ i, |x i| ≤ 2 := by
  letI : NeZero n := ⟨by omega⟩
  classical
  let values : Finset Int := Finset.univ.image fun i : ZMod n ↦ |x i|
  have hvalues : values.Nonempty := by
    exact Finset.image_nonempty.mpr Finset.univ_nonempty
  let maximum : Int := values.max' hvalues
  have hmaximum_mem : maximum ∈ values := Finset.max'_mem values hvalues
  rcases Finset.mem_image.mp hmaximum_mem with ⟨imax, _, himax⟩
  have hmax : ∀ j, |x j| ≤ |x imax| := by
    intro j
    have hjmem : |x j| ∈ values := by
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have hjle : |x j| ≤ maximum := Finset.le_max' values _ hjmem
    simpa [himax] using hjle
  have himax_le : |x imax| ≤ 2 :=
    carryEquation_abs_at_max_le_two hp hy hx imax hmax
  intro i
  exact le_trans (hmax i) himax_le

/-- At an index where a carry solution has maximal absolute value, the
manuscript's input bound gives the preliminary bound three for every odd-prime
case, including `p = 3`. -/
theorem carryEquation_abs_at_max_le_three {p n : Nat} (hp : 3 ≤ p)
    {y x : ZMod n → Int} (hy : ∀ i, |y i| ≤ 2 * (p : Int))
    (hx : CarryEquation p y x) (i : ZMod n)
    (hmax : ∀ j, |x j| ≤ |x i|) : |x i| ≤ 3 := by
  have hrec := hx (i + 1)
  have hindex : i + 1 - 1 = i := by ring
  rw [hindex] at hrec
  have hpnonneg : (0 : Int) ≤ (p : Int) := Int.natCast_nonneg p
  have hbound : (p : Int) * |x i| ≤ 2 * (p : Int) + |x i| := by
    calc
      (p : Int) * |x i| = |(p : Int)| * |x i| := by
        rw [abs_of_nonneg hpnonneg]
      _ = |(p : Int) * x i| := (abs_mul _ _).symm
      _ = |y (i + 1) + x (i + 1)| := by
        congr 1
        linarith
      _ ≤ |y (i + 1)| + |x (i + 1)| := abs_add_le _ _
      _ ≤ 2 * (p : Int) + |x i| :=
        add_le_add (hy (i + 1)) (hmax (i + 1))
  by_contra hnot
  have hlarge : (4 : Int) ≤ |x i| := by omega
  have hpcast : (3 : Int) ≤ (p : Int) := by exact_mod_cast hp
  nlinarith [abs_nonneg (x i)]

/-- For `p ≥ 3`, a cyclic carry solution whose input is bounded by `2p`
has every coordinate in the interval `[-3, 3]`. -/
theorem carryEquation_abs_le_three {p n : Nat} (hp : 3 ≤ p) (hn : 1 ≤ n)
    {y x : ZMod n → Int} (hy : ∀ i, |y i| ≤ 2 * (p : Int))
    (hx : CarryEquation p y x) : ∀ i, |x i| ≤ 3 := by
  letI : NeZero n := ⟨by omega⟩
  classical
  let values : Finset Int := Finset.univ.image fun i : ZMod n ↦ |x i|
  have hvalues : values.Nonempty := by
    exact Finset.image_nonempty.mpr Finset.univ_nonempty
  let maximum : Int := values.max' hvalues
  have hmaximum_mem : maximum ∈ values := Finset.max'_mem values hvalues
  rcases Finset.mem_image.mp hmaximum_mem with ⟨imax, _, himax⟩
  have hmax : ∀ j, |x j| ≤ |x imax| := by
    intro j
    have hjmem : |x j| ∈ values := by
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have hjle : |x j| ≤ maximum := Finset.le_max' values _ hjmem
    simpa [himax] using hjle
  have himax_le : |x imax| ≤ 3 :=
    carryEquation_abs_at_max_le_three hp hy hx imax hmax
  intro i
  exact le_trans (hmax i) himax_le

/-- In the boundary case `p = 3`, attaining absolute value three forces the
entire cyclic carry to be constantly `3` or constantly `-3`, with the input
constantly `6` or constantly `-6`, respectively. -/
theorem carryEquation_abs_eq_three_rigid {n : Nat} (hn : 1 ≤ n)
    {y x : ZMod n → Int} (hy : ∀ i, |y i| ≤ 6)
    (hx : CarryEquation 3 y x) (i : ZMod n) (hi : |x i| = 3) :
    ((∀ j, x j = 3) ∧ ∀ j, y j = 6) ∨
      ((∀ j, x j = -3) ∧ ∀ j, y j = -6) := by
  letI : NeZero n := ⟨by omega⟩
  have hbound : ∀ j, |x j| ≤ 3 :=
    carryEquation_abs_le_three (p := 3) (by omega) hn (by simpa using hy) hx
  have hstep (k : ZMod n) (hk : |x k| = 3) : x (k + 1) = x k := by
    have hrec := hx (k + 1)
    have hindex : k + 1 - 1 = k := by ring
    rw [hindex] at hrec
    have hybounds := abs_le.mp (hy (k + 1))
    have hxbounds := abs_le.mp (hbound (k + 1))
    by_cases hkpos : 0 ≤ x k
    · have hkval : x k = 3 := by
        rw [abs_of_nonneg hkpos] at hk
        omega
      omega
    · have hkneg : x k ≤ 0 := le_of_not_ge hkpos
      have hkval : x k = -3 := by
        rw [abs_of_nonpos hkneg] at hk
        omega
      omega
  have hiter : ∀ m : Nat, x (i + (m : ZMod n)) = x i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have hmag : |x (i + (m : ZMod n))| = 3 := by rw [ih, hi]
        calc
          x (i + ((m + 1 : Nat) : ZMod n)) =
              x ((i + (m : ZMod n)) + 1) := by
                congr 1
                push_cast
                ring
          _ = x (i + (m : ZMod n)) := hstep _ hmag
          _ = x i := ih
  have hallx (j : ZMod n) : x j = x i := by
    have hval : (((j - i).val : Nat) : ZMod n) = j - i :=
      ZMod.natCast_zmod_val (j - i)
    calc
      x j = x (i + (((j - i).val : Nat) : ZMod n)) := by rw [hval]; congr 1; ring
      _ = x i := hiter (j - i).val
  have hally (j : ZMod n) : y j = 2 * x i := by
    calc
      y j = (3 : Int) * x (j - 1) - x j := hx j
      _ = (3 : Int) * x i - x i := by rw [hallx (j - 1), hallx j]
      _ = 2 * x i := by ring
  by_cases hipos : 0 ≤ x i
  · have hival : x i = 3 := by
      rw [abs_of_nonneg hipos] at hi
      exact hi
    left
    constructor
    · intro j
      rw [hallx j, hival]
    · intro j
      rw [hally j, hival]
      norm_num
  · have hineg : x i ≤ 0 := le_of_not_ge hipos
    have hival : x i = -3 := by
      rw [abs_of_nonpos hineg] at hi
      omega
    right
    constructor
    · intro j
      rw [hallx j, hival]
    · intro j
      rw [hally j, hival]
      norm_num

/-- In niveau one, attaining the boundary absolute carry value three is
exactly the manuscript's constant-coordinate, full/empty-profile alternative
(up to interchanging the two profiles). -/
theorem niveauOneCarryEquation_boundary_classification {f : Nat} (hf : 1 ≤ f)
    (sigma sigma' : PhantomWeight 3 f) (J J' : Set (ZMod f))
    {x : ZMod f → Int}
    (hx : CarryEquation 3 (niveauOneCarryInput sigma sigma' J J') x)
    (i : ZMod f) (hi : |x i| = 3) :
    ((∀ k, x k = 3) ∧ (∀ k, sigma.u k = 3) ∧ (∀ k, sigma'.u k = 3) ∧
        (∀ k, k ∈ J) ∧ ∀ k, k ∉ J') ∨
      ((∀ k, x k = -3) ∧ (∀ k, sigma.u k = 3) ∧ (∀ k, sigma'.u k = 3) ∧
        (∀ k, k ∉ J) ∧ ∀ k, k ∈ J') := by
  have hy : ∀ k, |niveauOneCarryInput sigma sigma' J J' k| ≤ 6 := by
    intro k
    simpa using niveauOneCarryInput_abs_le sigma sigma' J J' k
  rcases carryEquation_abs_eq_three_rigid hf hy hx i hi with hpos | hneg
  · left
    refine ⟨hpos.1, ?_, ?_, ?_, ?_⟩
    · intro k
      exact (niveauOneCarryInput_eq_six_iff sigma sigma' J J' k).mp (hpos.2 k) |>.1
    · intro k
      exact (niveauOneCarryInput_eq_six_iff sigma sigma' J J' k).mp (hpos.2 k) |>.2.1
    · intro k
      exact (niveauOneCarryInput_eq_six_iff sigma sigma' J J' k).mp (hpos.2 k) |>.2.2.1
    · intro k
      exact (niveauOneCarryInput_eq_six_iff sigma sigma' J J' k).mp (hpos.2 k) |>.2.2.2
  · right
    refine ⟨hneg.1, ?_, ?_, ?_, ?_⟩
    · intro k
      exact (niveauOneCarryInput_eq_neg_six_iff sigma sigma' J J' k).mp (hneg.2 k) |>.1
    · intro k
      exact (niveauOneCarryInput_eq_neg_six_iff sigma sigma' J J' k).mp (hneg.2 k) |>.2.1
    · intro k
      exact (niveauOneCarryInput_eq_neg_six_iff sigma sigma' J J' k).mp (hneg.2 k) |>.2.2.1
    · intro k
      exact (niveauOneCarryInput_eq_neg_six_iff sigma sigma' J J' k).mp (hneg.2 k) |>.2.2.2

/-- A niveau-two carry can never attain absolute value three: either rigid
alternative would make one of the complementary profiles contain every index. -/
theorem niveauTwoCarryEquation_abs_ne_three {f : Nat} (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight 3 f) (J J' : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) (hJ' : ∀ i, i ∈ J' ↔ i + f ∉ J')
    {x : ZMod (2 * f) → Int}
    (hx : CarryEquation 3 (niveauTwoCarryInput hf sigma sigma' J J' hJ hJ') x) :
    ∀ i, |x i| ≠ 3 := by
  have hy : ∀ k, |niveauTwoCarryInput hf sigma sigma' J J' hJ hJ' k| ≤ 6 := by
    intro k
    simpa using niveauTwoCarryInput_abs_le hf sigma sigma' J J' hJ hJ' k
  intro i hi
  rcases carryEquation_abs_eq_three_rigid (by omega) hy hx i hi with hpos | hneg
  · have hallJ (k : ZMod (2 * f)) : k ∈ J :=
      (niveauTwoCarryInput_eq_six_iff hf sigma sigma' J J' hJ hJ' k).mp
        (hpos.2 k) |>.2.2.1
    have hnot : (0 : ZMod (2 * f)) + f ∉ J := (hJ 0).mp (hallJ 0)
    exact hnot (hallJ ((0 : ZMod (2 * f)) + f))
  · have hallJ' (k : ZMod (2 * f)) : k ∈ J' :=
      (niveauTwoCarryInput_eq_neg_six_iff hf sigma sigma' J J' hJ hJ' k).mp
        (hneg.2 k) |>.2.2.2
    have hnot : (0 : ZMod (2 * f)) + f ∉ J' := (hJ' 0).mp (hallJ' 0)
    exact hnot (hallJ' ((0 : ZMod (2 * f)) + f))

/-- Consequently every niveau-two carry attached to two phantom weights at
`p = 3` lies in the interval `[-2, 2]`. -/
theorem niveauTwoCarryEquation_abs_le_two {f : Nat} (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight 3 f) (J J' : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) (hJ' : ∀ i, i ∈ J' ↔ i + f ∉ J')
    {x : ZMod (2 * f) → Int}
    (hx : CarryEquation 3 (niveauTwoCarryInput hf sigma sigma' J J' hJ hJ') x) :
    ∀ i, |x i| ≤ 2 := by
  have hy : ∀ k, |niveauTwoCarryInput hf sigma sigma' J J' hJ hJ' k| ≤ 6 := by
    intro k
    simpa using niveauTwoCarryInput_abs_le hf sigma sigma' J J' hJ hJ' k
  have hle : ∀ i, |x i| ≤ 3 :=
    carryEquation_abs_le_three (p := 3) (by omega) (by omega) hy hx
  have hne : ∀ i, |x i| ≠ 3 :=
    niveauTwoCarryEquation_abs_ne_three hf sigma sigma' J J' hJ hJ' hx
  intro i
  have hlei := hle i
  have hnei := hne i
  omega

/-- For every `p ≥ 3`, niveau-one carries are bounded by two unless `p = 3`,
both phantom weights have all coordinates three, and the profiles are the
full and empty profiles in one of the two orders. -/
theorem niveauOneCarryEquation_bound_or_exception {p f : Nat} (hp : 3 ≤ p)
    (hf : 2 ≤ f) (sigma sigma' : PhantomWeight p f)
    (J J' : Set (ZMod f)) {x : ZMod f → Int}
    (hx : CarryEquation p (niveauOneCarryInput sigma sigma' J J') x) :
    (∀ i, |x i| ≤ 2) ∨
      (p = 3 ∧ (∀ k, sigma.u k = 3) ∧ (∀ k, sigma'.u k = 3) ∧
        (((∀ k, k ∈ J) ∧ ∀ k, k ∉ J') ∨
          ((∀ k, k ∉ J) ∧ ∀ k, k ∈ J'))) := by
  by_cases hp4 : 4 ≤ p
  · left
    exact carryEquation_abs_le_two hp4 (by omega)
      (niveauOneCarryInput_abs_le sigma sigma' J J') hx
  have hp3 : p = 3 := by omega
  subst p
  by_cases hall : ∀ i, |x i| ≤ 2
  · exact Or.inl hall
  · rcases not_forall.mp hall with ⟨i, hi⟩
    have hle3 : |x i| ≤ 3 := carryEquation_abs_le_three (p := 3) (by omega)
      (by omega) (by
        intro k
        simpa using niveauOneCarryInput_abs_le sigma sigma' J J' k) hx i
    have hi3 : |x i| = 3 := by omega
    rcases niveauOneCarryEquation_boundary_classification (by omega)
      sigma sigma' J J' hx i hi3 with hpos | hneg
    · right
      exact ⟨rfl, hpos.2.1, hpos.2.2.1,
        Or.inl ⟨hpos.2.2.2.1, hpos.2.2.2.2⟩⟩
    · right
      exact ⟨rfl, hneg.2.1, hneg.2.2.1,
        Or.inr ⟨hneg.2.2.2.1, hneg.2.2.2.2⟩⟩

/-- Ordered niveau-one exponent equality refines the sharp carry bound by
including the manuscript's exact determinant twist in the exceptional branch. -/
theorem niveauOneCarryEquation_bound_or_exception_with_twist {p f : Nat}
    (hp : 3 ≤ p) (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight p f) (J J' : Set (ZMod f))
    {x : ZMod f → Int}
    (hExp : profileCharacterExponents hf sigma (.niveauOne J) =
      profileCharacterExponents hf sigma' (.niveauOne J'))
    (hx : CarryEquation p (niveauOneCarryInput sigma sigma' J J') x) :
    (∀ i, |x i| ≤ 2) ∨
      (p = 3 ∧ (∀ k, sigma.u k = 3) ∧ (∀ k, sigma'.u k = 3) ∧
        (((∀ k, k ∈ J) ∧ ∀ k, k ∉ J') ∨
          ((∀ k, k ∉ J) ∧ ∀ k, k ∈ J')) ∧
        sigma'.t - sigma.t =
          (((p ^ f - 1) / 2 : Nat) : ZMod (p ^ f - 1))) := by
  rcases niveauOneCarryEquation_bound_or_exception hp hf sigma sigma' J J' hx with
    hbound | hexception
  · exact Or.inl hbound
  · rcases hexception with ⟨hp3, hu, hu', hprofiles⟩
    subst p
    exact Or.inr ⟨rfl, hu, hu', hprofiles,
      niveauOneExceptionalDeterminantTwist hf sigma sigma' J J' hu hu'
        hprofiles hExp⟩

/-- Equality of actual ordered niveau-one characters gives the complete sharp
bound-or-exception dichotomy, including the exceptional determinant twist. -/
-- KLSposet.niveauOneCarryEquation_bound_or_exception_with_twist_of_pair_eq formalizes \label{lem:carry-equation} in poset.tex.
theorem niveauOneCarryEquation_bound_or_exception_with_twist_of_pair_eq
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 3 ≤ p) (hf : 2 ≤ f) (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f) (J J' : Set (ZMod f))
    {x : ZMod f → Int}
    (h : profileCharacterPair (by omega) hf chars sigma (.niveauOne J) =
      profileCharacterPair (by omega) hf chars sigma' (.niveauOne J'))
    (hx : CarryEquation p (niveauOneCarryInput sigma sigma' J J') x) :
    (∀ i, |x i| ≤ 2) ∨
      (p = 3 ∧ (∀ k, sigma.u k = 3) ∧ (∀ k, sigma'.u k = 3) ∧
        (((∀ k, k ∈ J) ∧ ∀ k, k ∉ J') ∨
          ((∀ k, k ∉ J) ∧ ∀ k, k ∈ J')) ∧
        sigma'.t - sigma.t =
          (((p ^ f - 1) / 2 : Nat) : ZMod (p ^ f - 1))) := by
  apply niveauOneCarryEquation_bound_or_exception_with_twist hp hf sigma sigma' J J'
  · exact niveauOneProfileCharacterExponents_eq_of_pair_eq (by omega) hf chars
      sigma sigma' J J' h
  · exact hx

/-- For every `p ≥ 3`, niveau-two carries attached to profile inputs are
uniformly bounded by two; the boundary exception cannot occur in niveau two. -/
theorem niveauTwoCarryEquation_abs_le_two_of_three_le {p f : Nat} (hp : 3 ≤ p)
    (hf : 2 ≤ f) (sigma sigma' : PhantomWeight p f)
    (J J' : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) (hJ' : ∀ i, i ∈ J' ↔ i + f ∉ J')
    {x : ZMod (2 * f) → Int}
    (hx : CarryEquation p (niveauTwoCarryInput hf sigma sigma' J J' hJ hJ') x) :
    ∀ i, |x i| ≤ 2 := by
  by_cases hp4 : 4 ≤ p
  · exact carryEquation_abs_le_two hp4 (by omega)
      (niveauTwoCarryInput_abs_le hf sigma sigma' J J' hJ hJ') hx
  have hp3 : p = 3 := by omega
  subst p
  exact niveauTwoCarryEquation_abs_le_two hf sigma sigma' J J' hJ hJ' hx

/-- The doubled niveau-two modulus is divisible by `p ^ f + 1`. -/
theorem powerPlusOne_dvd_powerDouble_sub_one {p f : Nat} (hp : 1 ≤ p) :
    p ^ f + 1 ∣ p ^ (2 * f) - 1 := by
  refine ⟨p ^ f - 1, ?_⟩
  rw [show 2 * f = f + f by omega, pow_add]
  have hq : 1 ≤ p ^ f := one_le_pow₀ hp
  calc
    p ^ f * p ^ f - 1 = (p ^ f * p ^ f + p ^ f) - (p ^ f + 1) := by omega
    _ = (p ^ f + 1) * p ^ f - (p ^ f + 1) := by ring_nf
    _ = (p ^ f + 1) * (p ^ f - 1) := by
      rw [Nat.mul_sub_left_distrib]
      simp

/-- Reduction of doubled niveau-two exponents modulo `p ^ f + 1`. -/
def reduceNiveauTwoExponentToPowerPlusOne (p f : Nat) (hp : 1 ≤ p) :
    ZMod (p ^ (2 * f) - 1) →+* ZMod (p ^ f + 1) :=
  ZMod.castHom (powerPlusOne_dvd_powerDouble_sub_one hp)
    (ZMod (p ^ f + 1))

/-- The canonical `(p ^ f + 1)` lift from niveau one vanishes after
reduction modulo `p ^ f + 1`. -/
theorem reduceNiveauTwoExponentToPowerPlusOne_liftQPlusOne
    {p f : Nat} (hp : 1 ≤ p) (a : ZMod (p ^ f - 1)) :
    reduceNiveauTwoExponentToPowerPlusOne p f hp (liftQPlusOne p f a) = 0 := by
  change reduceNiveauTwoExponentToPowerPlusOne p f hp
    (((p ^ f + 1) * a.val : Nat) : ZMod (p ^ (2 * f) - 1)) = 0
  rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]

/-- The doubled niveau-two modulus is divisible by `3^f + 1`. -/
theorem threePowerPlusOne_dvd_threePowerDouble_sub_one (f : Nat) :
    3 ^ f + 1 ∣ 3 ^ (2 * f) - 1 := by
  refine ⟨3 ^ f - 1, ?_⟩
  rw [show 2 * f = f + f by omega, pow_add]
  have hq : 1 ≤ 3 ^ f := one_le_pow₀ (by omega)
  calc
    3 ^ f * 3 ^ f - 1 = (3 ^ f * 3 ^ f + 3 ^ f) - (3 ^ f + 1) := by omega
    _ = (3 ^ f + 1) * 3 ^ f - (3 ^ f + 1) := by ring_nf
    _ = (3 ^ f + 1) * (3 ^ f - 1) := by
      rw [Nat.mul_sub_left_distrib]
      simp

/-- Reduction of doubled niveau-two exponents modulo `3^f + 1`. -/
def reduceNiveauTwoExponentToQPlusOne (f : Nat) :
    ZMod (3 ^ (2 * f) - 1) →+* ZMod (3 ^ f + 1) :=
  ZMod.castHom (threePowerPlusOne_dvd_threePowerDouble_sub_one f)
    (ZMod (3 ^ f + 1))

/-- The canonical `q + 1` lift from niveau one vanishes after reduction
modulo `3^f + 1`. -/
theorem reduceNiveauTwoExponentToQPlusOne_liftQPlusOne (f : Nat)
    (a : ZMod (3 ^ f - 1)) :
    reduceNiveauTwoExponentToQPlusOne f (liftQPlusOne 3 f a) = 0 := by
  change reduceNiveauTwoExponentToQPlusOne f
    (((3 ^ f + 1) * a.val : Nat) : ZMod (3 ^ (2 * f) - 1)) = 0
  rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]

/-- Restriction of doubled cyclic coordinates to their first half. -/
def firstHalfCoordinates {f : Nat} (_hf : 2 ≤ f)
    (y : ZMod (2 * f) → Int) : ZMod f → Int := fun i => by
  letI : NeZero (2 * f) := ⟨by omega⟩
  exact y (i.val : ZMod (2 * f))

/-- A doubled weighted sum whose two halves add pointwise to `c` is a
multiple of `p ^ f + 1` plus the weighted sum of the signed first half. -/
theorem manuscriptCyclicWeightedSum_complementary_decomposition
    {p f : Nat} (hf : 2 ≤ f) (y : ZMod (2 * f) → Int) (c : Int)
    (hy : ∀ i, y (i + f) = c - y i) :
    manuscriptCyclicWeightedSum p (2 * f) y =
      ((p : Int) ^ f + 1) *
          manuscriptCyclicWeightedSum p f (firstHalfCoordinates hf y) +
        manuscriptCyclicWeightedSum p f
          (fun i => c - 2 * firstHalfCoordinates hf y i) := by
  rw [manuscriptCyclicWeightedSum_eq_sum_range,
    manuscriptCyclicWeightedSum_eq_sum_range,
    manuscriptCyclicWeightedSum_eq_sum_range]
  have hrange : Finset.range (2 * f) = Finset.range (f + f) := by
    congr 1
    omega
  rw [hrange, Finset.sum_range_add]
  have hfirst :
      (∑ j ∈ Finset.range f,
          (p : Int) ^ (2 * f - j) * y (j : ZMod (2 * f))) =
        (p : Int) ^ f *
          ∑ j ∈ Finset.range f,
            (p : Int) ^ (f - j) * firstHalfCoordinates hf y (j : ZMod f) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt := Finset.mem_range.mp hj
    simp only [firstHalfCoordinates, ZMod.val_natCast_of_lt hjlt]
    rw [show 2 * f - j = f + (f - j) by omega, pow_add]
    ring
  have hsecond :
      (∑ j ∈ Finset.range f,
          (p : Int) ^ (2 * f - (f + j)) *
            y ((f + j : Nat) : ZMod (2 * f))) =
        ∑ j ∈ Finset.range f,
          (p : Int) ^ (f - j) *
            (c - firstHalfCoordinates hf y (j : ZMod f)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt := Finset.mem_range.mp hj
    have hindex : ((f + j : Nat) : ZMod (2 * f)) =
        (j : ZMod (2 * f)) + f := by
      push_cast
      ring
    rw [hindex, hy]
    simp only [firstHalfCoordinates, ZMod.val_natCast_of_lt hjlt]
    rw [show 2 * f - (f + j) = f - j by omega]
  rw [hfirst, hsecond]
  rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A nonempty Horner expansion with every digit equal to `1` or `-1`
cannot vanish in base at least two. -/
theorem cyclicWeightedSumAux_signedUnit_ne_zero {p f : Nat}
    (hp : 2 ≤ p) (hf : 1 ≤ f) (z : ZMod f → Int)
    (hz : ∀ i, z i = 1 ∨ z i = -1) :
    cyclicWeightedSumAux p f z f ≠ 0 := by
  intro hzero
  have hfsucc : f = (f - 1) + 1 := by omega
  have hrec : cyclicWeightedSumAux p f z f =
      (p : Int) * cyclicWeightedSumAux p f z (f - 1) +
        z ((f - 1 : Nat) : ZMod f) := by
    calc
      cyclicWeightedSumAux p f z f =
          cyclicWeightedSumAux p f z ((f - 1) + 1) := by
            exact congrArg (fun k => cyclicWeightedSumAux p f z k) hfsucc
      _ = (p : Int) * cyclicWeightedSumAux p f z (f - 1) +
          z ((f - 1 : Nat) : ZMod f) := by rw [cyclicWeightedSumAux]
  rcases hz ((f - 1 : Nat) : ZMod f) with hlast | hlast
  · rw [hrec, hlast] at hzero
    have hdiv : (p : Int) ∣ 1 := ⟨-cyclicWeightedSumAux p f z (f - 1), by
      ring_nf at hzero ⊢
      linarith⟩
    have hpOne : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using hdiv)
    have hpEq : p = 1 := Nat.dvd_one.mp hpOne
    omega
  · rw [hrec, hlast] at hzero
    have hdiv : (p : Int) ∣ 1 := ⟨cyclicWeightedSumAux p f z (f - 1), by
      ring_nf at hzero ⊢
      linarith⟩
    have hpOne : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using hdiv)
    have hpEq : p = 1 := Nat.dvd_one.mp hpOne
    omega

/-- The absolute value of a signed-unit Horner expansion is bounded by the
corresponding base-`p` geometric sum. -/
theorem cyclicWeightedSumAux_signedUnit_bound {p f : Nat}
    (hp : 2 ≤ p) (z : ZMod f → Int) (hz : ∀ i, z i = 1 ∨ z i = -1)
    (k : Nat) :
    ((p : Int) - 1) * |cyclicWeightedSumAux p f z k| ≤
      (p : Int) ^ k - 1 := by
  induction k with
  | zero => simp [cyclicWeightedSumAux]
  | succ k ih =>
      rw [cyclicWeightedSumAux]
      have hzabs : |z ((k : Nat) : ZMod f)| = 1 := by
        rcases hz ((k : Nat) : ZMod f) with hk | hk <;> simp [hk]
      have hpInt : (2 : Int) ≤ (p : Int) := by exact_mod_cast hp
      calc
        ((p : Int) - 1) *
            |(p : Int) * cyclicWeightedSumAux p f z k + z (k : ZMod f)| ≤
          ((p : Int) - 1) *
            (|(p : Int) * cyclicWeightedSumAux p f z k| + |z (k : ZMod f)|) :=
              mul_le_mul_of_nonneg_left (abs_add_le _ _) (by omega)
        _ = ((p : Int) - 1) *
            ((p : Int) * |cyclicWeightedSumAux p f z k| + 1) := by
              rw [abs_mul, abs_of_nonneg (by omega), hzabs]
        _ ≤ (p : Int) * ((p : Int) ^ k - 1) + ((p : Int) - 1) := by
              nlinarith
        _ = (p : Int) ^ (k + 1) - 1 := by rw [pow_succ]; ring

/-- The modulus `p ^ f + 1` cannot divide `(p - 1)` times a nonempty
signed-unit base-`p` weighted sum. -/
theorem powerPlusOne_not_dvd_subOne_mul_signedUnitWeightedSum
    {p f : Nat} (hp : 3 ≤ p) (hf : 2 ≤ f) (z : ZMod f → Int)
    (hz : ∀ i, z i = 1 ∨ z i = -1) :
    ¬ ((p : Int) ^ f + 1) ∣
      ((p : Int) - 1) * manuscriptCyclicWeightedSum p f z := by
  intro hdvd
  let a := cyclicWeightedSumAux p f z f
  have hweighted : manuscriptCyclicWeightedSum p f z = (p : Int) * a := by rfl
  rw [hweighted] at hdvd
  have hdvd' : ((p : Int) ^ f + 1) ∣
      (p : Int) * (((p : Int) - 1) * a) := by
    rcases hdvd with ⟨d, hd⟩
    refine ⟨d, ?_⟩
    rw [← hd]
    ring
  have hpow : p ^ f = p * p ^ (f - 1) := by
    calc
      p ^ f = p ^ ((f - 1) + 1) := by
        congr 1
        omega
      _ = p ^ (f - 1) * p := by rw [pow_succ]
      _ = p * p ^ (f - 1) := by ring
  have hcop : Nat.Coprime (p ^ f + 1) p := by
    rw [hpow]
    rw [Nat.coprime_comm]
    exact (Nat.coprime_mul_left_add_right p 1 (p ^ (f - 1))).2
      (Nat.coprime_one_right p)
  have hdvdNat : p ^ f + 1 ∣
      p * (((p : Int) - 1) * a).natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd'
    simpa [Int.natAbs_mul, Nat.mul_comm, Nat.mul_left_comm,
      Nat.mul_assoc] using this
  have hcancelNat : p ^ f + 1 ∣ (((p : Int) - 1) * a).natAbs :=
    hcop.dvd_of_dvd_mul_left hdvdNat
  have hcancel : ((p : Int) ^ f + 1) ∣ ((p : Int) - 1) * a := by
    apply Int.natAbs_dvd_natAbs.mp
    change p ^ f + 1 ∣ (((p : Int) - 1) * a).natAbs
    exact hcancelNat
  have ha : a ≠ 0 := cyclicWeightedSumAux_signedUnit_ne_zero
    (by omega) (by omega) z hz
  have hprod : ((p : Int) - 1) * a ≠ 0 := by
    apply mul_ne_zero
    · have hpInt : (3 : Int) ≤ (p : Int) := by exact_mod_cast hp
      omega
    · exact ha
  have hlow : (p : Int) ^ f + 1 ≤ |((p : Int) - 1) * a| :=
    Int.le_of_dvd (abs_pos.mpr hprod) ((dvd_abs _ _).2 hcancel)
  have hupper := cyclicWeightedSumAux_signedUnit_bound
    (p := p) (f := f) (by omega) z hz f
  rw [abs_mul, abs_of_nonneg (by omega : (0 : Int) ≤ (p : Int) - 1)] at hlow
  nlinarith

/-- The integral coordinate vector selected by a niveau-two profile of a
critical phantom weight. -/
noncomputable def criticalNiveauTwoSelectedCoordinates {p f : Nat}
    (K : Set (ZMod (2 * f))) (hK : ∀ i, i ∈ K ↔ i + f ∉ K)
    (i : ZMod (2 * f)) : Int :=
  ((Profile.niveauTwo K hK).indicator i : Int) * ((p : Int) - 1)

/-- The signs of a niveau-two profile, restricted to the first half-cycle. -/
noncomputable def criticalNiveauTwoFirstHalfSign {f : Nat} (_hf : 2 ≤ f)
    (K : Set (ZMod (2 * f))) (hK : ∀ i, i ∈ K ↔ i + f ∉ K)
    (i : ZMod f) : Int := by
  letI : NeZero (2 * f) := ⟨by omega⟩
  exact (Profile.niveauTwo K hK).sign (i.val : ZMod (2 * f))

/-- Selected critical coordinates in opposite halves are complementary. -/
theorem criticalNiveauTwoSelectedCoordinates_complementary {p f : Nat}
    (K : Set (ZMod (2 * f))) (hK : ∀ i, i ∈ K ↔ i + f ∉ K) :
    ∀ i, criticalNiveauTwoSelectedCoordinates (p := p) K hK (i + f) =
      (p : Int) - 1 - criticalNiveauTwoSelectedCoordinates (p := p) K hK i := by
  classical
  intro i
  by_cases hi : i ∈ K
  · have hif : i + f ∉ K := (hK i).mp hi
    simp [criticalNiveauTwoSelectedCoordinates, Profile.indicator,
      Profile.Contains, Profile.set, hi, hif]
  · have hif : i + f ∈ K := by
      by_contra hnot
      exact hi ((hK i).mpr hnot)
    simp [criticalNiveauTwoSelectedCoordinates, Profile.indicator,
      Profile.Contains, Profile.set, hi, hif]

/-- Every first-half profile sign is `1` or `-1`. -/
theorem criticalNiveauTwoFirstHalfSign_eq_one_or_neg_one {f : Nat}
    (hf : 2 ≤ f) (K : Set (ZMod (2 * f)))
    (hK : ∀ i, i ∈ K ↔ i + f ∉ K) :
    ∀ i, criticalNiveauTwoFirstHalfSign hf K hK i = 1 ∨
      criticalNiveauTwoFirstHalfSign hf K hK i = -1 := by
  intro i
  classical
  by_cases hi : (i.val : ZMod (2 * f)) ∈ K
  · right
    simp [criticalNiveauTwoFirstHalfSign, Profile.sign, Profile.indicator,
      Profile.Contains, Profile.set, hi]
  · left
    simp [criticalNiveauTwoFirstHalfSign, Profile.sign, Profile.indicator,
      Profile.Contains, Profile.set, hi]

/-- The signed complementary coordinate in the doubled-sum decomposition is
`p - 1` times the profile sign. -/
theorem criticalNiveauTwoSelectedCoordinates_signed {p f : Nat}
    (hf : 2 ≤ f) (K : Set (ZMod (2 * f)))
    (hK : ∀ i, i ∈ K ↔ i + f ∉ K) :
    ∀ i, (p : Int) - 1 -
        2 * firstHalfCoordinates hf
          (criticalNiveauTwoSelectedCoordinates (p := p) K hK) i =
      ((p : Int) - 1) * criticalNiveauTwoFirstHalfSign hf K hK i := by
  intro i
  classical
  by_cases hi : (i.val : ZMod (2 * f)) ∈ K
  · simp [firstHalfCoordinates, criticalNiveauTwoSelectedCoordinates,
      criticalNiveauTwoFirstHalfSign, Profile.sign, Profile.indicator,
      Profile.Contains, Profile.set, hi]
    ring
  · simp [firstHalfCoordinates, criticalNiveauTwoSelectedCoordinates,
      criticalNiveauTwoFirstHalfSign, Profile.sign, Profile.indicator,
      Profile.Contains, Profile.set, hi]

/-- The selected critical doubled weighted sum reduces to `(p - 1)` times a
signed-unit weighted sum on the first half-cycle. -/
theorem criticalNiveauTwoSelectedWeightedSum_decomposition {p f : Nat}
    (hf : 2 ≤ f) (K : Set (ZMod (2 * f)))
    (hK : ∀ i, i ∈ K ↔ i + f ∉ K) :
    manuscriptCyclicWeightedSum p (2 * f)
        (criticalNiveauTwoSelectedCoordinates (p := p) K hK) =
      ((p : Int) ^ f + 1) * manuscriptCyclicWeightedSum p f
          (firstHalfCoordinates hf
            (criticalNiveauTwoSelectedCoordinates (p := p) K hK)) +
        ((p : Int) - 1) * manuscriptCyclicWeightedSum p f
          (criticalNiveauTwoFirstHalfSign hf K hK) := by
  rw [manuscriptCyclicWeightedSum_complementary_decomposition hf
    (criticalNiveauTwoSelectedCoordinates (p := p) K hK) ((p : Int) - 1)
    (criticalNiveauTwoSelectedCoordinates_complementary K hK)]
  congr 1
  rw [manuscriptCyclicWeightedSum_eq_sum_range,
    manuscriptCyclicWeightedSum_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [criticalNiveauTwoSelectedCoordinates_signed hf K hK]
  ring

/-- The manuscript weighted sum of an anti-periodic doubled vector factors
through its first half. -/
theorem manuscriptCyclicWeightedSum_antiPeriodic {p f : Nat} (hf : 2 ≤ f)
    (y : ZMod (2 * f) → Int) (hy : ∀ i, y (i + f) = -y i) :
    manuscriptCyclicWeightedSum p (2 * f) y =
      ((p : Int) ^ f - 1) *
        manuscriptCyclicWeightedSum p f (firstHalfCoordinates hf y) := by
  rw [manuscriptCyclicWeightedSum_eq_sum_range,
    manuscriptCyclicWeightedSum_eq_sum_range]
  have hrange : Finset.range (2 * f) = Finset.range (f + f) := by
    congr 1
    omega
  rw [hrange, Finset.sum_range_add]
  have hfirst :
      (∑ j ∈ Finset.range f,
          (p : Int) ^ (2 * f - j) * y (j : ZMod (2 * f))) =
        (p : Int) ^ f *
          ∑ j ∈ Finset.range f,
            (p : Int) ^ (f - j) * firstHalfCoordinates hf y (j : ZMod f) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt := Finset.mem_range.mp hj
    simp only [firstHalfCoordinates, ZMod.val_natCast_of_lt hjlt]
    rw [show 2 * f - j = f + (f - j) by omega, pow_add]
    ring
  have hsecond :
      (∑ j ∈ Finset.range f,
          (p : Int) ^ (2 * f - (f + j)) *
            y ((f + j : Nat) : ZMod (2 * f))) =
        -∑ j ∈ Finset.range f,
            (p : Int) ^ (f - j) * firstHalfCoordinates hf y (j : ZMod f) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt := Finset.mem_range.mp hj
    have hindex : ((f + j : Nat) : ZMod (2 * f)) =
        (j : ZMod (2 * f)) + f := by
      push_cast
      ring
    rw [hindex, hy]
    simp only [firstHalfCoordinates, ZMod.val_natCast_of_lt hjlt]
    rw [show 2 * f - (f + j) = f - j by omega]
    ring
  rw [hfirst, hsecond]
  ring

/-- A ternary cyclic prefix sum is bounded by the corresponding
constant-three prefix sum. -/
theorem cyclicWeightedSumAux_abs_le_const_three (f : Nat) (z : ZMod f → Int)
    (hz : ∀ i, |z i| ≤ 3) (k : Nat) :
    |cyclicWeightedSumAux 3 f z k| ≤
      cyclicWeightedSumAux 3 f (fun _ => 3) k := by
  induction k with
  | zero => simp [cyclicWeightedSumAux]
  | succ k ih =>
      rw [cyclicWeightedSumAux, cyclicWeightedSumAux]
      calc
        |3 * cyclicWeightedSumAux 3 f z k + z (k : ZMod f)| ≤
            |3 * cyclicWeightedSumAux 3 f z k| + |z (k : ZMod f)| :=
          abs_add_le _ _
        _ = 3 * |cyclicWeightedSumAux 3 f z k| + |z (k : ZMod f)| := by
          rw [abs_mul]
          norm_num
        _ ≤ 3 * cyclicWeightedSumAux 3 f (fun _ => 3) k + 3 := by
          exact add_le_add (mul_le_mul_of_nonneg_left ih (by norm_num)) (hz _)

/-- A cyclic prefix sum with every coordinate equal to `3` or `-3` is
divisible by three. -/
theorem three_dvd_cyclicWeightedSumAux_of_eq_three_or_neg_three
    (f : Nat) (z : ZMod f → Int) (hz : ∀ i, z i = 3 ∨ z i = -3) (k : Nat) :
    (3 : Int) ∣ cyclicWeightedSumAux 3 f z k := by
  induction k with
  | zero => simp [cyclicWeightedSumAux]
  | succ k ih =>
      rcases ih with ⟨c, hc⟩
      rcases hz (k : ZMod f) with hk | hk
      · refine ⟨3 * c + 1, ?_⟩
        simp [cyclicWeightedSumAux, hc, hk]
        ring
      · refine ⟨3 * c - 1, ?_⟩
        simp [cyclicWeightedSumAux, hc, hk]
        ring

/-- A nonempty signed ternary weighted sum is nonzero, divisible by nine,
and bounded by the constant-three geometric sum. -/
theorem signedThreeManuscriptCyclicWeightedSum_properties {f : Nat}
    (hf : 2 ≤ f) (z : ZMod f → Int) (hz : ∀ i, z i = 3 ∨ z i = -3) :
    (9 : Int) ∣ manuscriptCyclicWeightedSum 3 f z ∧
      manuscriptCyclicWeightedSum 3 f z ≠ 0 ∧
      2 * |manuscriptCyclicWeightedSum 3 f z| ≤
        9 * ((3 : Int) ^ f - 1) := by
  let a := cyclicWeightedSumAux 3 f z f
  let b := cyclicWeightedSumAux 3 f (fun _ => 3) f
  have habs : |a| ≤ b := cyclicWeightedSumAux_abs_le_const_three f z (fun i => by
    rcases hz i with hi | hi <;> simp [hi]) f
  have hadiv : (3 : Int) ∣ a :=
    three_dvd_cyclicWeightedSumAux_of_eq_three_or_neg_three f z hz f
  have hb := cyclicWeightedSumAux_const_three f f
  have hman : manuscriptCyclicWeightedSum 3 f z = 3 * a := by
    rfl
  constructor
  · rcases hadiv with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [hman, hc]
    ring
  constructor
  · intro hzero
    have haZero : a = 0 := by omega
    have hfpos : 1 ≤ f := by omega
    have hfsucc : f = (f - 1) + 1 := by omega
    have hprevDiv :=
      three_dvd_cyclicWeightedSumAux_of_eq_three_or_neg_three f z hz (f - 1)
    rcases hprevDiv with ⟨c, hc⟩
    have haRec : cyclicWeightedSumAux 3 f z f =
        3 * cyclicWeightedSumAux 3 f z (f - 1) + z ((f - 1 : Nat) : ZMod f) := by
      calc
        cyclicWeightedSumAux 3 f z f =
            cyclicWeightedSumAux 3 f z ((f - 1) + 1) := by
              exact congrArg (fun k => cyclicWeightedSumAux 3 f z k) hfsucc
        _ = 3 * cyclicWeightedSumAux 3 f z (f - 1) +
            z ((f - 1 : Nat) : ZMod f) := by
              rw [cyclicWeightedSumAux]
              norm_num
    change cyclicWeightedSumAux 3 f z f = 0 at haZero
    rcases hz ((f - 1 : Nat) : ZMod f) with hlast | hlast
    · rw [haRec, hc, hlast] at haZero
      omega
    · rw [haRec, hc, hlast] at haZero
      omega
  · rw [hman, abs_mul]
    norm_num
    nlinarith

/-- The factor `3^f + 1` cannot divide twice a nonzero signed ternary
weighted sum. -/
theorem threePowerPlusOne_not_dvd_two_signedThreeWeightedSum {f : Nat}
    (hf : 2 ≤ f) (z : ZMod f → Int) (hz : ∀ i, z i = 3 ∨ z i = -3) :
    ¬ ((3 : Int) ^ f + 1) ∣ 2 * manuscriptCyclicWeightedSum 3 f z := by
  intro hdvd
  rcases signedThreeManuscriptCyclicWeightedSum_properties hf z hz with
    ⟨hnine, hne, hbound⟩
  rcases hdvd with ⟨c, hc⟩
  rcases hnine with ⟨d, hd⟩
  have hpow : (3 : Int) ^ f = 9 * (3 : Int) ^ (f - 2) := by
    rw [show f = 2 + (f - 2) by omega, pow_add]
    norm_num
  have hcNine : (9 : Int) ∣ c := by
    refine ⟨2 * d - (3 : Int) ^ (f - 2) * c, ?_⟩
    rw [hd, hpow] at hc
    nlinarith
  have hcAbs : |c| < 9 := by
    have hqpos : 0 < (3 : Int) ^ f + 1 := by positivity
    have habsEq : |2 * manuscriptCyclicWeightedSum 3 f z| =
        ((3 : Int) ^ f + 1) * |c| := by
      rw [hc, abs_mul, abs_of_pos hqpos]
    have hstrict : 9 * ((3 : Int) ^ f - 1) <
        9 * ((3 : Int) ^ f + 1) := by nlinarith
    have htwo : |2 * manuscriptCyclicWeightedSum 3 f z| =
        2 * |manuscriptCyclicWeightedSum 3 f z| := by
      rw [abs_mul]
      norm_num
    rw [← htwo, habsEq] at hbound
    nlinarith [abs_nonneg c]
  rcases hcNine with ⟨e, rfl⟩
  have : e = 0 := by
    rw [abs_mul] at hcAbs
    norm_num at hcAbs
    have := abs_nonneg e
    omega
  subst e
  simp at hc
  exact hne (by omega)

/-- The signed coordinate vector attached to a niveau-two profile. -/
noncomputable def niveauTwoSignedCoordinates {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (K : Set (ZMod (2 * f)))
    (hK : ∀ i, i ∈ K ↔ i + f ∉ K) (i : ZMod (2 * f)) : Int :=
  (Profile.niveauTwo K hK).sign i * (sigma.periodicU hf i : Int)

/-- Niveau-two signed coordinates are anti-periodic. -/
theorem niveauTwoSignedCoordinates_antiPeriodic {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (K : Set (ZMod (2 * f)))
    (hK : ∀ i, i ∈ K ↔ i + f ∉ K) :
    ∀ i, niveauTwoSignedCoordinates hf sigma K hK (i + f) =
      -niveauTwoSignedCoordinates hf sigma K hK i := by
  intro i
  have hperiodic : sigma.periodicU hf (i + f) = sigma.periodicU hf i := by
    simp only [PhantomWeight.periodicU]
    rw [periodicIndex_eq_castHom, periodicIndex_eq_castHom]
    simp
  have hsign :
      (Profile.niveauTwo (f := f) K hK).sign (i + (f : ZMod (2 * f))) =
        -(Profile.niveauTwo (f := f) K hK).sign i := by
    classical
    by_cases hi : i ∈ K
    · have hif : i + f ∉ K := (hK i).mp hi
      simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hi, hif]
    · have hif : i + f ∈ K := by
        by_contra hnot
        exact hi ((hK i).mpr hnot)
      simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hi, hif]
  simp only [niveauTwoSignedCoordinates, hperiodic]
  rw [hsign]
  ring

/-- For a constant-three weight, the first half of the signed niveau-two
coordinate vector consists entirely of `3` and `-3`. -/
theorem niveauTwoSignedCoordinates_firstHalf_eq_three_or_neg_three {f : Nat}
    (hf : 2 ≤ f) (sigma : PhantomWeight 3 f) (hu : ∀ i, sigma.u i = 3)
    (K : Set (ZMod (2 * f))) (hK : ∀ i, i ∈ K ↔ i + f ∉ K) :
    ∀ i, firstHalfCoordinates hf (niveauTwoSignedCoordinates hf sigma K hK) i = 3 ∨
      firstHalfCoordinates hf (niveauTwoSignedCoordinates hf sigma K hK) i = -3 := by
  letI : NeZero f := ⟨by omega⟩
  intro i
  classical
  by_cases hi : (i.val : ZMod (2 * f)) ∈ K
  · right
    simp only [firstHalfCoordinates, niveauTwoSignedCoordinates, Profile.sign,
      Profile.indicator, Profile.Contains, Profile.set]
    rw [if_pos hi]
    simp [PhantomWeight.periodicU, hu]
  · left
    simp only [firstHalfCoordinates, niveauTwoSignedCoordinates, Profile.sign,
      Profile.indicator, Profile.Contains, Profile.set]
    rw [if_neg hi]
    simp [PhantomWeight.periodicU, hu]

/-- A niveau-one profile character pair cannot equal a niveau-two profile
character pair for an exceptional constant-three target weight. -/
-- KLSposet.crossNiveauExceptionalProfiles_ne_of_pair_eq formalizes \label{rem:exceptional-case} in poset.tex.
theorem crossNiveauExceptionalProfiles_ne_of_pair_eq {f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem 3 f I A)
    (sigma sigma' : PhantomWeight 3 f) (hu' : ∀ i, sigma'.u i = 3)
    (J : Set (ZMod f)) (K : Set (ZMod (2 * f)))
    (hK : ∀ i, i ∈ K ↔ i + f ∉ K) :
    profileCharacterPair (by omega) hf chars sigma (.niveauOne J) ≠
      profileCharacterPair (by omega) hf chars sigma' (.niveauTwo K hK) := by
  intro hpair
  have hcross := crossNiveauProfileCharacterExponents_eq_of_pair_eq
    (by omega) hf chars sigma sigma' J K hK hpair
  have hKzero : reduceNiveauTwoExponentToQPlusOne f
      (niveauTwoProfileSum hf sigma' K) = 0 := by
    have h := congrArg (reduceNiveauTwoExponentToQPlusOne f) hcross.1
    simp only [map_add, reduceNiveauTwoExponentToQPlusOne_liftQPlusOne,
      zero_add] at h
    exact h.symm
  have hKcZero : reduceNiveauTwoExponentToQPlusOne f
      (niveauTwoProfileSum hf sigma' Kᶜ) = 0 := by
    have h := congrArg (reduceNiveauTwoExponentToQPlusOne f) hcross.2
    simp only [map_add, reduceNiveauTwoExponentToQPlusOne_liftQPlusOne,
      zero_add] at h
    exact h.symm
  let y := niveauTwoSignedCoordinates hf sigma' K hK
  have hred : reduceNiveauTwoExponentToQPlusOne f
      (translationExponent 3 (2 * f) (by omega) y) = 0 := by
    have hsigned := translationExponent_niveauTwo_signed hf sigma' K hK
    change translationExponent 3 (2 * f) (by omega) y =
      niveauTwoProfileSum hf sigma' Kᶜ - niveauTwoProfileSum hf sigma' K at hsigned
    rw [hsigned, map_sub, hKcZero, hKzero, sub_zero]
  have hmod :
      ((manuscriptCyclicWeightedSum 3 (2 * f) y : Int) : ZMod (3 ^ f + 1)) = 0 := by
    calc
      ((manuscriptCyclicWeightedSum 3 (2 * f) y : Int) : ZMod (3 ^ f + 1)) =
          reduceNiveauTwoExponentToQPlusOne f
            ((manuscriptCyclicWeightedSum 3 (2 * f) y : Int) :
              ZMod (3 ^ (2 * f) - 1)) := by rw [map_intCast]
      _ = reduceNiveauTwoExponentToQPlusOne f
          (translationExponent 3 (2 * f) (by omega) y) := by
        rw [manuscriptCyclicWeightedSum_cast (by omega) y]
      _ = 0 := hred
  have hdiv : ((3 : Int) ^ f + 1) ∣ manuscriptCyclicWeightedSum 3 (2 * f) y := by
    have hnat := (ZMod.intCast_zmod_eq_zero_iff_dvd
      (manuscriptCyclicWeightedSum 3 (2 * f) y) (3 ^ f + 1)).mp hmod
    norm_num at hnat ⊢
    exact hnat
  let z := firstHalfCoordinates hf y
  have hanti : manuscriptCyclicWeightedSum 3 (2 * f) y =
      ((3 : Int) ^ f - 1) * manuscriptCyclicWeightedSum 3 f z :=
    manuscriptCyclicWeightedSum_antiPeriodic hf y
      (niveauTwoSignedCoordinates_antiPeriodic hf sigma' K hK)
  have htwo : ((3 : Int) ^ f + 1) ∣
      2 * manuscriptCyclicWeightedSum 3 f z := by
    rcases hdiv with ⟨c, hc⟩
    refine ⟨manuscriptCyclicWeightedSum 3 f z - c, ?_⟩
    rw [hanti] at hc
    nlinarith
  exact threePowerPlusOne_not_dvd_two_signedThreeWeightedSum hf z
    (niveauTwoSignedCoordinates_firstHalf_eq_three_or_neg_three
      hf sigma' hu' K hK) htwo

/-- The full/empty niveau-one profiles give the canonical ordered exponent
equality for the exceptional constant-three weights and half-period twist. -/
theorem niveauOneExceptionalCanonicalExponents {f : Nat} (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight 3 f)
    (hu : ∀ k, sigma.u k = 3) (hu' : ∀ k, sigma'.u k = 3)
    (ht : sigma'.t - sigma.t =
      (((3 ^ f - 1) / 2 : Nat) : ZMod (3 ^ f - 1))) :
    profileCharacterExponents hf sigma (.niveauOne Set.univ) =
      profileCharacterExponents hf sigma' (.niveauOne ∅) := by
  have hfull := niveauOneProfileSum_all_three_univ f hf sigma hu
  have hfull' := niveauOneProfileSum_all_three_univ f hf sigma' hu'
  have hneg := threePowerHalf_neg f
  have hempty (tau : PhantomWeight 3 f) :
      niveauOneProfileSum hf tau ∅ = 0 := by
    simp [niveauOneProfileSum]
  change OrderedCharacterExponents.niveauOne
      (sigma.t + niveauOneProfileSum hf sigma Set.univ)
      (sigma.t + niveauOneProfileSum hf sigma (Set.univ : Set (ZMod f))ᶜ) =
    OrderedCharacterExponents.niveauOne
      (sigma'.t + niveauOneProfileSum hf sigma' ∅)
      (sigma'.t + niveauOneProfileSum hf sigma' (∅ : Set (ZMod f))ᶜ)
  simp only [Set.compl_univ, Set.compl_empty]
  rw [hfull, hfull', hempty sigma, hempty sigma']
  simp only [add_zero]
  congr 1
  · rw [sub_eq_iff_eq_add] at ht
    simpa [add_comm] using ht.symm
  · rw [sub_eq_iff_eq_add] at ht
    have hdouble :
        (((3 ^ f - 1) / 2 : Nat) : ZMod (3 ^ f - 1)) +
            (((3 ^ f - 1) / 2 : Nat) : ZMod (3 ^ f - 1)) = 0 := by
      rw [← neg_eq_iff_add_eq_zero, hneg]
    rw [ht]
    calc
      sigma.t = sigma.t + 0 := by simp
      _ = sigma.t +
          ((((3 ^ f - 1) / 2 : Nat) : ZMod (3 ^ f - 1)) +
            (((3 ^ f - 1) / 2 : Nat) : ZMod (3 ^ f - 1))) := by rw [hdouble]
      _ = (((3 ^ f - 1) / 2 : Nat) : ZMod (3 ^ f - 1)) + sigma.t +
          (((3 ^ f - 1) / 2 : Nat) : ZMod (3 ^ f - 1)) := by ring

/-- The canonical full/empty exceptional input has constant carry three. -/
theorem niveauOneExceptionalCanonicalCarry {f : Nat}
    (sigma sigma' : PhantomWeight 3 f)
    (hu : ∀ k, sigma.u k = 3) (hu' : ∀ k, sigma'.u k = 3) :
    CarryEquation 3 (niveauOneCarryInput sigma sigma' Set.univ ∅)
      (fun _ : ZMod f => 3) := by
  intro i
  simp [niveauOneCarryInput, Profile.sign, Profile.indicator,
    Profile.Contains, Profile.set, hu i, hu' i]

/-- Every niveau-one exponent witness for the exceptional weights is the
canonical full/empty pair, in one of its two orders. -/
theorem niveauOneExceptionalProfiles {f : Nat} (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight 3 f)
    (hu : ∀ k, sigma.u k = 3) (hu' : ∀ k, sigma'.u k = 3)
    (ht : sigma'.t - sigma.t =
      (((3 ^ f - 1) / 2 : Nat) : ZMod (3 ^ f - 1)))
    (J J' : Set (ZMod f))
    (hExp : profileCharacterExponents hf sigma (.niveauOne J) =
      profileCharacterExponents hf sigma' (.niveauOne J')) :
    ((∀ k, k ∈ J) ∧ ∀ k, k ∉ J') ∨
      ((∀ k, k ∉ J) ∧ ∀ k, k ∈ J') := by
  have hcanonical :=
    niveauOneExceptionalCanonicalExponents hf sigma sigma' hu hu' ht
  have hxcanonical := niveauOneExceptionalCanonicalCarry sigma sigma' hu hu'
  rcases niveauOneCarryEquation_existsUnique (by omega) hf sigma sigma' J J' hExp with
    ⟨x, hx, _⟩
  have hparity : ∀ i, Even ((3 : Int) - x i) := by
    exact niveauOneCarryEquation_sameParity (by omega) hf sigma sigma'
      Set.univ ∅ J J' hcanonical hExp hxcanonical hx
  have hbound : ∀ i, |x i| ≤ 3 := by
    exact carryEquation_abs_le_three (by omega) (by omega)
      (niveauOneCarryInput_abs_le sigma sigma' J J') hx
  have hboundary : ∃ i, |x i| = 3 := by
    by_contra hnone
    push_neg at hnone
    have hone (i : ZMod f) : x i = -1 ∨ x i = 1 := by
      rcases hparity i with ⟨c, hc⟩
      rcases abs_le.mp (hbound i) with ⟨hlower, hupper⟩
      have hnepos : x i ≠ 3 := by
        intro hi
        apply hnone i
        simp [hi]
      have hneneg : x i ≠ -3 := by
        intro hi
        apply hnone i
        simp [hi]
      omega
    have hy (i : ZMod f) :
        niveauOneCarryInput sigma sigma' J J' i = -6 ∨
          niveauOneCarryInput sigma sigma' J J' i = 0 ∨
          niveauOneCarryInput sigma sigma' J J' i = 6 := by
      classical
      by_cases hi : i ∈ J <;> by_cases hi' : i ∈ J' <;>
        simp [niveauOneCarryInput, Profile.sign, Profile.indicator,
          Profile.Contains, Profile.set, hi, hi', hu i, hu' i]
    have hrec := hx 0
    rcases hone ((0 : ZMod f) - 1) with hprev | hprev <;>
      rcases hone 0 with hzero | hzero <;>
      rcases hy 0 with hinput | hinput | hinput <;> omega
  rcases hboundary with ⟨i, hi⟩
  rcases niveauOneCarryEquation_boundary_classification (by omega)
      sigma sigma' J J' hx i hi with hpos | hneg
  · exact Or.inl ⟨hpos.2.2.2.1, hpos.2.2.2.2⟩
  · exact Or.inr ⟨hneg.2.2.2.1, hneg.2.2.2.2⟩

/-- Equality of actual ordered niveau-one characters has only the canonical
full/empty exceptional witnesses. -/
-- KLSposet.niveauOneExceptionalProfiles_of_pair_eq formalizes \label{rem:exceptional-case} in poset.tex.
theorem niveauOneExceptionalProfiles_of_pair_eq {f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem 3 f I A)
    (sigma sigma' : PhantomWeight 3 f)
    (hu : ∀ k, sigma.u k = 3) (hu' : ∀ k, sigma'.u k = 3)
    (ht : sigma'.t - sigma.t =
      (((3 ^ f - 1) / 2 : Nat) : ZMod (3 ^ f - 1)))
    (J J' : Set (ZMod f))
    (h : profileCharacterPair (by omega) hf chars sigma (.niveauOne J) =
      profileCharacterPair (by omega) hf chars sigma' (.niveauOne J')) :
    ((∀ k, k ∈ J) ∧ ∀ k, k ∉ J') ∨
      ((∀ k, k ∉ J) ∧ ∀ k, k ∈ J') := by
  apply niveauOneExceptionalProfiles hf sigma sigma' hu hu' ht J J'
  exact niveauOneProfileCharacterExponents_eq_of_pair_eq (by omega) hf chars
    sigma sigma' J J' h

/-- The exceptional weights have no common niveau-two ordered exponent pair. -/
theorem niveauTwoExceptionalProfiles_ne {f : Nat} (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight 3 f)
    (hu : ∀ k, sigma.u k = 3) (hu' : ∀ k, sigma'.u k = 3)
    (ht : sigma'.t - sigma.t =
      (((3 ^ f - 1) / 2 : Nat) : ZMod (3 ^ f - 1)))
    (K K' : Set (ZMod (2 * f)))
    (hK : ∀ i, i ∈ K ↔ i + f ∉ K) (hK' : ∀ i, i ∈ K' ↔ i + f ∉ K') :
    profileCharacterExponents hf sigma (.niveauTwo K hK) ≠
      profileCharacterExponents hf sigma' (.niveauTwo K' hK') := by
  intro hExp
  have hcanonical :=
    niveauOneExceptionalCanonicalExponents hf sigma sigma' hu hu' ht
  have hxcanonical := niveauOneExceptionalCanonicalCarry sigma sigma' hu hu'
  rcases niveauTwoCarryEquation_existsUnique (by omega) hf sigma sigma' K K' hK hK'
      hExp with ⟨x, hx, _⟩
  have hparity : ∀ i, Even ((3 : Int) - x i) := by
    exact crossNiveauCarryEquation_sameParity (by omega) hf sigma sigma'
      Set.univ ∅ K K' hK hK' hcanonical hExp hxcanonical hx
  have hbound : ∀ i, |x i| ≤ 2 :=
    niveauTwoCarryEquation_abs_le_two hf sigma sigma' K K' hK hK' hx
  have hone (i : ZMod (2 * f)) : x i = -1 ∨ x i = 1 := by
    rcases hparity i with ⟨c, hc⟩
    rcases abs_le.mp (hbound i) with ⟨hlower, hupper⟩
    omega
  have hy (i : ZMod (2 * f)) :
      niveauTwoCarryInput hf sigma sigma' K K' hK hK' i = -6 ∨
        niveauTwoCarryInput hf sigma sigma' K K' hK hK' i = 0 ∨
        niveauTwoCarryInput hf sigma sigma' K K' hK hK' i = 6 := by
    classical
    by_cases hi : i ∈ K <;> by_cases hi' : i ∈ K' <;>
      simp [niveauTwoCarryInput, PhantomWeight.periodicU, Profile.sign,
        Profile.indicator, Profile.Contains, Profile.set, hi, hi',
        hu (periodicIndex hf i), hu' (periodicIndex hf i)]
  have hrec := hx 0
  rcases hone ((0 : ZMod (2 * f)) - 1) with hprev | hprev <;>
    rcases hone 0 with hzero | hzero <;>
    rcases hy 0 with hinput | hinput | hinput <;> omega

/-- The exceptional weights likewise have no common niveau-two ordered
character pair. -/
-- KLSposet.niveauTwoExceptionalProfiles_ne_of_pair_eq formalizes \label{rem:exceptional-case} in poset.tex.
theorem niveauTwoExceptionalProfiles_ne_of_pair_eq {f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem 3 f I A)
    (sigma sigma' : PhantomWeight 3 f)
    (hu : ∀ k, sigma.u k = 3) (hu' : ∀ k, sigma'.u k = 3)
    (ht : sigma'.t - sigma.t =
      (((3 ^ f - 1) / 2 : Nat) : ZMod (3 ^ f - 1)))
    (K K' : Set (ZMod (2 * f)))
    (hK : ∀ i, i ∈ K ↔ i + f ∉ K) (hK' : ∀ i, i ∈ K' ↔ i + f ∉ K') :
    profileCharacterPair (by omega) hf chars sigma (.niveauTwo K hK) ≠
      profileCharacterPair (by omega) hf chars sigma' (.niveauTwo K' hK') := by
  intro h
  apply niveauTwoExceptionalProfiles_ne hf sigma sigma' hu hu' ht K K' hK hK'
  exact niveauTwoProfileCharacterExponents_eq_of_pair_eq (by omega) hf chars
    sigma sigma' K K' hK hK' h

/-- In the exceptional constant-three, half-period situation, neither
semisimple-character set contains the other. -/
-- KLSposet.exceptionalSemisimpleCharacterSets_incomparable formalizes \label{rem:exceptional-case} in poset.tex.
theorem exceptionalSemisimpleCharacterSets_incomparable {f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem 3 f I A)
    (sigma sigma' : PhantomWeight 3 f)
    (hu : ∀ k, sigma.u k = 3) (hu' : ∀ k, sigma'.u k = 3)
    (ht : sigma'.t - sigma.t =
      (((3 ^ f - 1) / 2 : Nat) : ZMod (3 ^ f - 1))) :
    ¬ semisimpleCharacterSet (by omega) hf chars sigma ⊆
        semisimpleCharacterSet (by omega) hf chars sigma' ∧
      ¬ semisimpleCharacterSet (by omega) hf chars sigma' ⊆
        semisimpleCharacterSet (by omega) hf chars sigma := by
  classical
  letI : Nontrivial (ZMod f) := ZMod.nontrivial_iff.mpr (by omega)
  let J : Set (ZMod f) := {0}
  have hJnotAll : ¬ ∀ k, k ∈ J := by
    intro h
    have hone := h 1
    simp [J] at hone
  have hJnotNone : ¬ ∀ k, k ∉ J := by
    intro h
    exact h 0 (by simp [J])
  have htrev : sigma.t - sigma'.t =
      (((3 ^ f - 1) / 2 : Nat) : ZMod (3 ^ f - 1)) := by
    calc
      sigma.t - sigma'.t = -(sigma'.t - sigma.t) := by ring
      _ = -(((3 ^ f - 1) / 2 : Nat) : ZMod (3 ^ f - 1)) := by rw [ht]
      _ = (((3 ^ f - 1) / 2 : Nat) : ZMod (3 ^ f - 1)) := threePowerHalf_neg f
  constructor
  · intro hsubset
    let rho := profileCharacterPair (by omega) hf chars sigma (.niveauOne J)
    have hrho : rho ∈ semisimpleCharacterSet (by omega) hf chars sigma :=
      (mem_semisimpleCharacterSet_iff (by omega) hf chars sigma rho).mpr
        ⟨.niveauOne J, rfl⟩
    rcases (mem_semisimpleCharacterSet_iff (by omega) hf chars sigma' rho).mp
      (hsubset hrho) with ⟨P, hP⟩
    cases P with
    | niveauOne J' =>
        have hclass := niveauOneExceptionalProfiles_of_pair_eq hf chars
          sigma sigma' hu hu' ht J J' hP.symm
        rcases hclass with hclass | hclass
        · exact hJnotAll hclass.1
        · exact hJnotNone hclass.1
    | niveauTwo K hK =>
        exact crossNiveauExceptionalProfiles_ne_of_pair_eq hf chars
          sigma sigma' hu' J K hK hP.symm
  · intro hsubset
    let rho := profileCharacterPair (by omega) hf chars sigma' (.niveauOne J)
    have hrho : rho ∈ semisimpleCharacterSet (by omega) hf chars sigma' :=
      (mem_semisimpleCharacterSet_iff (by omega) hf chars sigma' rho).mpr
        ⟨.niveauOne J, rfl⟩
    rcases (mem_semisimpleCharacterSet_iff (by omega) hf chars sigma rho).mp
      (hsubset hrho) with ⟨P, hP⟩
    cases P with
    | niveauOne J' =>
        have hclass := niveauOneExceptionalProfiles_of_pair_eq hf chars
          sigma' sigma hu' hu htrev J J' hP.symm
        rcases hclass with hclass | hclass
        · exact hJnotAll hclass.1
        · exact hJnotNone hclass.1
    | niveauTwo K hK =>
        exact crossNiveauExceptionalProfiles_ne_of_pair_eq hf chars
          sigma' sigma hu J K hK hP.symm

/-- At a maximal carry coordinate, the scalar-character input bound `p`
forces the carry to have absolute value at most one. -/
theorem carryEquation_abs_at_max_le_one {p n : Nat} (hp : 3 ≤ p)
    {y x : ZMod n → Int} (hy : ∀ i, |y i| ≤ (p : Int))
    (hx : CarryEquation p y x) (i : ZMod n)
    (hmax : ∀ j, |x j| ≤ |x i|) : |x i| ≤ 1 := by
  have hrec := hx (i + 1)
  have hindex : i + 1 - 1 = i := by ring
  rw [hindex] at hrec
  have hpnonneg : (0 : Int) ≤ (p : Int) := Int.natCast_nonneg p
  have hbound : (p : Int) * |x i| ≤ (p : Int) + |x i| := by
    calc
      (p : Int) * |x i| = |(p : Int)| * |x i| := by
        rw [abs_of_nonneg hpnonneg]
      _ = |(p : Int) * x i| := (abs_mul _ _).symm
      _ = |y (i + 1) + x (i + 1)| := by
        congr 1
        linarith
      _ ≤ |y (i + 1)| + |x (i + 1)| := abs_add_le _ _
      _ ≤ (p : Int) + |x i| :=
        add_le_add (hy (i + 1)) (hmax (i + 1))
  by_contra hnot
  have hlarge : (2 : Int) ≤ |x i| := by omega
  have hpcast : (3 : Int) ≤ (p : Int) := by exact_mod_cast hp
  nlinarith [abs_nonneg (x i)]

/-- A cyclic scalar-character carry equation with input bounded by `p` has
every carry coordinate in `[-1, 1]`. -/
theorem carryEquation_abs_le_one {p n : Nat} (hp : 3 ≤ p) (hn : 1 ≤ n)
    {y x : ZMod n → Int} (hy : ∀ i, |y i| ≤ (p : Int))
    (hx : CarryEquation p y x) : ∀ i, |x i| ≤ 1 := by
  letI : NeZero n := ⟨by omega⟩
  classical
  let values : Finset Int := Finset.univ.image fun i : ZMod n ↦ |x i|
  have hvalues : values.Nonempty := by
    exact Finset.image_nonempty.mpr Finset.univ_nonempty
  let maximum : Int := values.max' hvalues
  have hmaximum_mem : maximum ∈ values := Finset.max'_mem values hvalues
  rcases Finset.mem_image.mp hmaximum_mem with ⟨imax, _, himax⟩
  have hmax : ∀ j, |x j| ≤ |x imax| := by
    intro j
    have hjmem : |x j| ∈ values := by
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have hjle : |x j| ≤ maximum := Finset.le_max' values _ hjmem
    simpa [himax] using hjle
  have himax_le : |x imax| ≤ 1 :=
    carryEquation_abs_at_max_le_one hp hy hx imax hmax
  intro i
  exact le_trans (hmax i) himax_le

/-- A zero weighted residue whose coordinates lie in `[-p, p]` has a unique
integral cyclic carry, and every coordinate of that carry lies in `[-1, 1]`.
This packages the bounded cyclic carry observation used in the proof of
strictness for all three local operations. -/
theorem boundedCyclicCarry_existsUnique_of_translationExponent_eq_zero
    {p n : Nat} (hp : 3 ≤ p) (hn : 2 ≤ n) {y : ZMod n → Int}
    (hzero : translationExponent p n hn y = 0)
    (hy : ∀ i, |y i| ≤ (p : Int)) :
    ∃! x : ZMod n → Int,
      CarryEquation p y x ∧ ∀ i, |x i| ≤ 1 := by
  rcases carryEquation_existsUnique_of_translationExponent_eq_zero
      (by omega : 2 ≤ p) hn hzero with ⟨x, hx, hUnique⟩
  refine ⟨x, ⟨hx, carryEquation_abs_le_one hp (by omega) hy hx⟩, ?_⟩
  intro x' hx'
  exact hUnique x' hx'.1

/-- Scalarity of a niveau-one profile character pair makes its selected and
complementary profile sums equal. -/
theorem niveauOneProfileSum_eq_compl_of_scalar {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma : PhantomWeight p f) (J : Set (ZMod f))
    (hscalar : (profileCharacterPair hp hf chars sigma (.niveauOne J)).IsScalar) :
    niveauOneProfileSum hf sigma J = niveauOneProfileSum hf sigma Jᶜ := by
  have hchar := hscalar
  rw [profileCharacterPair_eq_realize_exponents] at hchar
  change niveauOneExponentCharacter hp hf chars
      (sigma.t + niveauOneProfileSum hf sigma J) =
    niveauOneExponentCharacter hp hf chars
      (sigma.t + niveauOneProfileSum hf sigma Jᶜ) at hchar
  have hexp : sigma.t + niveauOneProfileSum hf sigma J =
      sigma.t + niveauOneProfileSum hf sigma Jᶜ := by
    apply chars.niveauOneExactOrder
    simpa [niveauOneExponentCharacter] using hchar
  exact add_left_cancel hexp

/-- Scalarity of a niveau-two profile character pair likewise makes its two
profile sums equal. -/
theorem niveauTwoProfileSum_eq_compl_of_scalar {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma : PhantomWeight p f) (J : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hscalar : (profileCharacterPair hp hf chars sigma (.niveauTwo J hJ)).IsScalar) :
    niveauTwoProfileSum hf sigma J = niveauTwoProfileSum hf sigma Jᶜ := by
  have hchar := hscalar
  rw [profileCharacterPair_eq_realize_exponents] at hchar
  change niveauTwoExponentCharacter hp hf chars
      (liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma J) =
    niveauTwoExponentCharacter hp hf chars
      (liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma Jᶜ) at hchar
  have hexp : liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma J =
      liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma Jᶜ := by
    apply chars.niveauTwo_exactOrder
    simpa [niveauTwoExponentCharacter] using hchar
  exact add_left_cancel hexp

/-- The signed coordinates occurring in the scalar niveau-one carry equation. -/
noncomputable def niveauOneScalarCarryInput {p f : Nat}
    (sigma : PhantomWeight p f) (J : Set (ZMod f)) (i : ZMod f) : Int :=
  (Profile.niveauOne J).sign i * (sigma.u i : Int)

/-- The periodically extended signed coordinates in the scalar niveau-two
carry equation. -/
noncomputable def niveauTwoScalarCarryInput {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (J : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) (i : ZMod (2 * f)) : Int :=
  (Profile.niveauTwo J hJ).sign i * (sigma.periodicU hf i : Int)

/-- The scalar niveau-two carry input is independent of the proof of
complementarity and respects equality of its carrier set. -/
theorem niveauTwoScalarCarryInput_congr {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (J K : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hK : ∀ i, i ∈ K ↔ i + f ∉ K) (h : J = K) :
    niveauTwoScalarCarryInput hf sigma J hJ =
      niveauTwoScalarCarryInput hf sigma K hK := by
  subst K
  rfl

/-- Scalar niveau-one character equality makes the signed input lie in the
cyclic carry lattice. -/
theorem translationExponent_niveauOneScalarCarryInput_eq_zero {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma : PhantomWeight p f) (J : Set (ZMod f))
    (hscalar : (profileCharacterPair hp hf chars sigma (.niveauOne J)).IsScalar) :
    translationExponent p f hf (niveauOneScalarCarryInput sigma J) = 0 := by
  calc
    translationExponent p f hf (niveauOneScalarCarryInput sigma J) =
        niveauOneProfileSum hf sigma Jᶜ - niveauOneProfileSum hf sigma J := by
      simpa [niveauOneScalarCarryInput] using
        translationExponent_niveauOne_signed hf sigma J
    _ = 0 := by
      rw [niveauOneProfileSum_eq_compl_of_scalar hp hf chars sigma J hscalar]
      exact sub_self _

/-- Scalar niveau-two character equality makes the periodic signed input lie
in the doubled cyclic carry lattice. -/
theorem translationExponent_niveauTwoScalarCarryInput_eq_zero {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma : PhantomWeight p f) (J : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hscalar : (profileCharacterPair hp hf chars sigma (.niveauTwo J hJ)).IsScalar) :
    translationExponent p (2 * f) (by omega)
      (niveauTwoScalarCarryInput hf sigma J hJ) = 0 := by
  calc
    translationExponent p (2 * f) (by omega)
        (niveauTwoScalarCarryInput hf sigma J hJ) =
        niveauTwoProfileSum hf sigma Jᶜ - niveauTwoProfileSum hf sigma J := by
      simpa [niveauTwoScalarCarryInput] using
        translationExponent_niveauTwo_signed hf sigma J hJ
    _ = 0 := by
      rw [niveauTwoProfileSum_eq_compl_of_scalar hp hf chars sigma J hJ hscalar]
      exact sub_self _

/-- Every niveau-one scalar input coordinate has absolute value at most `p`. -/
theorem niveauOneScalarCarryInput_abs_le {p f : Nat}
    (sigma : PhantomWeight p f) (J : Set (ZMod f)) :
    ∀ i, |niveauOneScalarCarryInput sigma J i| ≤ (p : Int) := by
  intro i
  simp only [niveauOneScalarCarryInput, abs_mul, Profile.abs_sign, one_mul,
    abs_of_nonneg (Int.natCast_nonneg (sigma.u i))]
  exact_mod_cast sigma.u_le i

/-- Every niveau-two scalar input coordinate has absolute value at most `p`. -/
theorem niveauTwoScalarCarryInput_abs_le {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (J : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) :
    ∀ i, |niveauTwoScalarCarryInput hf sigma J hJ i| ≤ (p : Int) := by
  intro i
  simp only [niveauTwoScalarCarryInput, abs_mul, Profile.abs_sign, one_mul,
    abs_of_nonneg (Int.natCast_nonneg (sigma.periodicU hf i))]
  exact_mod_cast sigma.u_le (periodicIndex hf i)

/-- The niveau-two scalar input changes sign after one half-period. -/
theorem niveauTwoScalarCarryInput_antiPeriodic {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (J : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) :
    ∀ i, niveauTwoScalarCarryInput hf sigma J hJ (i + f) =
      -niveauTwoScalarCarryInput hf sigma J hJ i := by
  have h := niveauTwoCarryInput_antiPeriodic hf
    (PhantomWeight.unramified p f 0) sigma J J hJ hJ
  simpa [niveauTwoCarryInput, niveauTwoScalarCarryInput,
    PhantomWeight.periodicU, PhantomWeight.unramified, PhantomWeight.constantWeight] using h

/-- The niveau-one case of the scalar-carry corollary: the signed coordinates
have a unique cyclic carry, and every carry is bounded by one. -/
-- KLSposet.niveauOneScalarCarry formalizes \label{cor:scalar-carry} in poset.tex.
theorem niveauOneScalarCarry {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hp : 3 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma : PhantomWeight p f) (J : Set (ZMod f))
    (hscalar : (profileCharacterPair (by omega) hf chars sigma (.niveauOne J)).IsScalar) :
    ∃! y : ZMod f → Int,
      CarryEquation p (niveauOneScalarCarryInput sigma J) y ∧
        ∀ i, |y i| ≤ 1 := by
  rcases carryEquation_existsUnique_of_translationExponent_eq_zero
      (by omega) hf
      (translationExponent_niveauOneScalarCarryInput_eq_zero
        (by omega) hf chars sigma J hscalar) with ⟨y, hy, hyuniq⟩
  refine ⟨y, ⟨hy, carryEquation_abs_le_one hp (by omega)
    (niveauOneScalarCarryInput_abs_le sigma J) hy⟩, ?_⟩
  intro y' hy'
  exact hyuniq y' hy'.1

/-- The niveau-two case of the scalar-carry corollary, including the required
half-period anti-symmetry and the sharp bound. -/
-- KLSposet.niveauTwoScalarCarry formalizes \label{cor:scalar-carry} in poset.tex.
theorem niveauTwoScalarCarry {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hp : 3 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma : PhantomWeight p f) (J : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hscalar : (profileCharacterPair (by omega) hf chars sigma (.niveauTwo J hJ)).IsScalar) :
    ∃! y : ZMod (2 * f) → Int,
      CarryEquation p (niveauTwoScalarCarryInput hf sigma J hJ) y ∧
        (∀ i, y (i + f) = -y i) ∧ ∀ i, |y i| ≤ 1 := by
  rcases carryEquation_existsUnique_of_translationExponent_eq_zero
      (by omega) (by omega)
      (translationExponent_niveauTwoScalarCarryInput_eq_zero
        (by omega) hf chars sigma J hJ hscalar) with ⟨y, hy, hyuniq⟩
  refine ⟨y, ⟨hy, carryEquation_antiPeriodic (by omega) (by omega)
    (niveauTwoScalarCarryInput_antiPeriodic hf sigma J hJ) hy,
    carryEquation_abs_le_one hp (by omega)
      (niveauTwoScalarCarryInput_abs_le hf sigma J hJ) hy⟩, ?_⟩
  intro y' hy'
  exact hyuniq y' hy'.1

/-- A cyclic function equal to its predecessor at every index is constant. -/
theorem cyclicFunction_eq_const_of_pred_eq {n : Nat} (hn : 1 ≤ n)
    {y : ZMod n → Int} (h : ∀ i, y (i - 1) = y i) : ∀ i, y i = y 0 := by
  letI : NeZero n := ⟨by omega⟩
  intro i
  rw [← ZMod.natCast_zmod_val i]
  induction i.val with
  | zero => simp
  | succ k ih =>
      rw [← h ((k + 1 : Nat) : ZMod n)]
      convert ih using 1
      push_cast
      ring_nf

/-- A bounded anti-periodic scalar niveau-two carry has a zero coordinate.
Indeed, if all coordinates were nonzero, they would be `1` or `-1`; a sign
change would make the corresponding carry input have absolute value `p + 1`,
while no sign change would contradict anti-periodicity. -/
theorem niveauTwoScalarCarry_has_zero {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (J : Set (ZMod (2 * f)))
    (hJ : ∀ i, i ∈ J ↔ i + f ∉ J) {y : ZMod (2 * f) → Int}
    (hy : CarryEquation p (niveauTwoScalarCarryInput hf sigma J hJ) y)
    (hyAnti : ∀ i, y (i + f) = -y i)
    (hyBound : ∀ i, |y i| ≤ 1) :
    ∃ i, y i = 0 := by
  by_contra hzero
  push_neg at hzero
  have hpred : ∀ i, y (i - 1) = y i := by
    intro i
    have heq := hy i
    have hinput := niveauTwoScalarCarryInput_abs_le hf sigma J hJ i
    have hiRange := abs_le.mp (hyBound i)
    have hprevRange := abs_le.mp (hyBound (i - 1))
    have hiNonzero := hzero i
    have hprevNonzero := hzero (i - 1)
    have hiCases : y i = -1 ∨ y i = 1 := by omega
    have hprevCases : y (i - 1) = -1 ∨ y (i - 1) = 1 := by omega
    rcases hprevCases with hprev | hprev <;>
        rcases hiCases with hcurrent | hcurrent
    · rw [hprev, hcurrent]
    · rw [hprev, hcurrent] at heq ⊢
      rw [heq] at hinput
      have hcalc : (p : Int) * -1 - 1 = -(p : Int) - 1 := by ring
      rw [hcalc] at hinput
      have : |-(p : Int) - 1| = (p : Int) + 1 := by
        rw [abs_of_nonpos] <;> omega
      rw [this] at hinput
      omega
    · rw [hprev, hcurrent] at heq ⊢
      rw [heq] at hinput
      have hcalc : (p : Int) * 1 - -1 = (p : Int) + 1 := by ring
      rw [hcalc] at hinput
      have : |(p : Int) + 1| = (p : Int) + 1 := by
        rw [abs_of_nonneg (by omega)]
      rw [this] at hinput
      omega
    · rw [hprev, hcurrent]
  have hconstant := cyclicFunction_eq_const_of_pred_eq (by omega) hpred
  have hanti := hyAnti 0
  rw [hconstant (0 + f), hconstant 0] at hanti
  exact hzero 0 (by omega)

/-- A scalar niveau-one carry for a noncritical phantom weight has a zero
coordinate. -/
theorem niveauOneScalarCarry_has_zero_of_ne_critical {p f : Nat} (hp : 3 ≤ p)
    (sigma : PhantomWeight p f) (J : Set (ZMod f)) {y : ZMod f → Int}
    (hy : CarryEquation p (niveauOneScalarCarryInput sigma J) y)
    (hyBound : ∀ i, |y i| ≤ 1)
    (hcritical : sigma ≠ PhantomWeight.critical p f sigma.t) :
    ∃ i, y i = 0 := by
  classical
  by_contra hzero
  push_neg at hzero
  have hcoordinates : ∀ i, sigma.u i = p - 1 ∧ y (i - 1) = y i := by
    intro i
    have heq := hy i
    have hiBound := hyBound i
    have hprevBound := hyBound (i - 1)
    have hiNonzero := hzero i
    have hprevNonzero := hzero (i - 1)
    have hui := sigma.u_le i
    have hiRange := abs_le.mp hiBound
    have hprevRange := abs_le.mp hprevBound
    have hiCases : y i = -1 ∨ y i = 1 := by omega
    have hprevCases : y (i - 1) = -1 ∨ y (i - 1) = 1 := by omega
    by_cases hi : i ∈ J
    · simp [niveauOneScalarCarryInput, Profile.sign, Profile.indicator,
        Profile.Contains, Profile.set, hi] at heq
      rcases hprevCases with hprev | hprev <;>
          rcases hiCases with hcurrent | hcurrent <;>
          rw [hprev, hcurrent] at heq <;>
          constructor <;> omega
    · simp [niveauOneScalarCarryInput, Profile.sign, Profile.indicator,
        Profile.Contains, Profile.set, hi] at heq
      rcases hprevCases with hprev | hprev <;>
          rcases hiCases with hcurrent | hcurrent <;>
          rw [hprev, hcurrent] at heq <;>
          constructor <;> omega
  apply hcritical
  apply PhantomWeight.ext
  · funext i
    simpa [PhantomWeight.critical, PhantomWeight.constantWeight] using (hcoordinates i).1
  · rfl

/-- Adding the half-period swaps the two standard halves of a doubled cyclic
index. -/
theorem doubledAddHalf_val {f : Nat} (hf : 2 ≤ f) (i : ZMod (2 * f)) :
    (i + f).val = if i.val < f then i.val + f else i.val - f := by
  letI : NeZero (2 * f) := ⟨by omega⟩
  have hilt : i.val < 2 * f := ZMod.val_lt i
  simpa only [ZMod.natCast_zmod_val] using
    (show (((i.val : Nat) : ZMod (2 * f)) + f).val =
      if i.val < f then i.val + f else i.val - f from by
        simp only [ZMod.val_add,
          ZMod.val_natCast_of_lt (ZMod.val_lt i),
          ZMod.val_natCast_of_lt (by omega : f < 2 * f)]
        split_ifs with hhalf
        · rw [Nat.mod_eq_of_lt]
          omega
        · rw [Nat.mod_eq_sub_mod (by omega : 2 * f ≤ i.val + f)]
          have heq : i.val + f - 2 * f = i.val - f := by omega
          rw [heq, Nat.mod_eq_of_lt]
          omega)

/-- The sign selecting one standard half of a doubled cyclic index set. -/
noncomputable def doubledSheetSign {f : Nat} (i : ZMod (2 * f)) : Int :=
  if i.val < f then 1 else -1

/-- Away from a half-period seam, the sheet sign is unchanged by taking the
predecessor. -/
theorem doubledSheetSign_sub_one_eq_of_periodicIndex_ne_zero {f : Nat}
    (hf : 2 ≤ f) (i : ZMod (2 * f))
    (hperiodic : periodicIndex hf i ≠ 0) :
    doubledSheetSign (i - 1) = doubledSheetSign i := by
  letI : NeZero (2 * f) := ⟨by omega⟩
  have hilt : i.val < 2 * f := ZMod.val_lt i
  have hine : i.val ≠ 0 := by
    intro hi
    apply hperiodic
    rw [← ZMod.natCast_zmod_val i]
    simp [hi, periodicIndex_eq_castHom]
  have hsub :
      ((i.val : Nat) : ZMod (2 * f)) - 1 =
        ((i.val - 1 : Nat) : ZMod (2 * f)) := by
    rw [Nat.cast_sub (by omega : 1 ≤ i.val)]
    norm_num
  rw [← ZMod.natCast_zmod_val i]
  rw [hsub]
  simp only [doubledSheetSign,
    ZMod.val_natCast_of_lt hilt,
    ZMod.val_natCast_of_lt (by omega : i.val - 1 < 2 * f)]
  by_cases hhalf : i.val < f
  · rw [if_pos hhalf, if_pos (by omega : i.val - 1 < f)]
  · by_cases hseam : i.val = f
    · exfalso
      apply hperiodic
      rw [← ZMod.natCast_zmod_val i]
      simp [hseam, periodicIndex_eq_castHom]
    · rw [if_neg hhalf, if_neg (by omega : ¬i.val - 1 < f)]

/-- The doubled sheet sign with its first seam translated to `a`. -/
noncomputable def shiftedDoubledSheetSign {f : Nat}
    (a i : ZMod (2 * f)) : Int :=
  doubledSheetSign (i - a)

/-- The unique lift of an index modulo `f` to the first translated
half-cycle beginning at `a`. -/
def shiftedFirstLift {f : Nat} (hf : 2 ≤ f) (a : ZMod (2 * f))
    (j : ZMod f) : ZMod (2 * f) :=
  a + ((j - periodicIndex hf a).val : Nat)

/-- The translated coordinate of `shiftedFirstLift` lies in the first
half-cycle and has the expected representative. -/
theorem shiftedFirstLift_sub_val {f : Nat} (hf : 2 ≤ f)
    (a : ZMod (2 * f)) (j : ZMod f) :
    (shiftedFirstLift hf a j - a).val =
      (j - periodicIndex hf a).val := by
  letI : NeZero (2 * f) := ⟨by omega⟩
  letI : NeZero f := ⟨by omega⟩
  have hlt : (j - periodicIndex hf a).val < 2 * f := by
    have := ZMod.val_lt (j - periodicIndex hf a)
    omega
  rw [shiftedFirstLift]
  have hsub :
      a + (((j - periodicIndex hf a).val : Nat) : ZMod (2 * f)) - a =
        ((j - periodicIndex hf a).val : Nat) := by ring
  rw [hsub, ZMod.val_natCast_of_lt hlt]

/-- Periodic reduction of the first translated lift returns the original
index. -/
theorem periodicIndex_shiftedFirstLift {f : Nat} (hf : 2 ≤ f)
    (a : ZMod (2 * f)) (j : ZMod f) :
    periodicIndex hf (shiftedFirstLift hf a j) = j := by
  letI : NeZero (2 * f) := ⟨by omega⟩
  letI : NeZero f := ⟨by omega⟩
  rw [periodicIndex_eq_castHom, shiftedFirstLift, map_add, map_natCast,
    ← periodicIndex_eq_castHom hf a]
  rw [ZMod.natCast_zmod_val]
  ring

/-- Every index in the first translated half-cycle is its canonical first
lift. -/
theorem shiftedFirstLift_periodicIndex_eq {f : Nat} (hf : 2 ≤ f)
    (a i : ZMod (2 * f)) (hi : (i - a).val < f) :
    shiftedFirstLift hf a (periodicIndex hf i) = i := by
  letI : NeZero (2 * f) := ⟨by omega⟩
  letI : NeZero f := ⟨by omega⟩
  have hperiodic :
      periodicIndex hf i - periodicIndex hf a = periodicIndex hf (i - a) := by
    rw [periodicIndex_eq_castHom, periodicIndex_eq_castHom,
      periodicIndex_eq_castHom]
    simp
  have hval :
      (periodicIndex hf i - periodicIndex hf a).val = (i - a).val := by
    rw [hperiodic]
    change (((i - a).val : Nat) : ZMod f).val = (i - a).val
    exact ZMod.val_natCast_of_lt hi
  rw [shiftedFirstLift, hval]
  rw [show (((i - a).val : Nat) : ZMod (2 * f)) = i - a by
    exact ZMod.natCast_zmod_val (i - a)]
  ring

/-- The niveau-one profile read from the first translated half of a
niveau-two profile. -/
def niveauOneSetAtShift {f : Nat} (hf : 2 ≤ f)
    (K : Set (ZMod (2 * f))) (a : ZMod (2 * f)) : Set (ZMod f) :=
  {j | shiftedFirstLift hf a j ∈ K}

/-- The niveau-two set obtained by using `J` on one translated sheet and its
complement on the other. -/
noncomputable def shiftedNiveauTwoSet {f : Nat} (hf : 2 ≤ f)
    (J : Set (ZMod f)) (a : ZMod (2 * f)) : Set (ZMod (2 * f)) :=
  {i | if (i - a).val < f then periodicIndex hf i ∈ J
    else periodicIndex hf i ∉ J}

/-- Membership in the shifted doubled set is its defining sheetwise rule. -/
@[simp]
theorem mem_shiftedNiveauTwoSet {f : Nat} (hf : 2 ≤ f)
    (J : Set (ZMod f)) (a i : ZMod (2 * f)) :
    i ∈ shiftedNiveauTwoSet hf J a ↔
      if (i - a).val < f then periodicIndex hf i ∈ J
      else periodicIndex hf i ∉ J :=
  Iff.rfl

/-- The shifted doubled set contains exactly one index in every half-period
pair. -/
theorem shiftedNiveauTwoSet_complementary {f : Nat} (hf : 2 ≤ f)
    (J : Set (ZMod f)) (a : ZMod (2 * f)) :
    ∀ i, i ∈ shiftedNiveauTwoSet hf J a ↔
      i + f ∉ shiftedNiveauTwoSet hf J a := by
  letI : NeZero (2 * f) := ⟨by omega⟩
  intro i
  have hperiodic : periodicIndex hf (i + f) = periodicIndex hf i := by
    rw [periodicIndex_eq_castHom, periodicIndex_eq_castHom]
    simp
  have hindex : i + f - a = (i - a) + f := by ring
  have hval := doubledAddHalf_val hf (i - a)
  by_cases hhalf : (i - a).val < f
  · have hshift : ¬(i + f - a).val < f := by
      rw [hindex, hval, if_pos hhalf]
      omega
    simp [shiftedNiveauTwoSet, hhalf, hshift, hperiodic]
  · have hshift : (i + f - a).val < f := by
      rw [hindex, hval, if_neg hhalf]
      have hlt := ZMod.val_lt (i - a)
      omega
    simp [shiftedNiveauTwoSet, hhalf, hshift, hperiodic]

/-- Reading a complementary niveau-two set on one translated half and then
doubling it reconstructs the original set. -/
theorem shiftedNiveauTwoSet_niveauOneSetAtShift {f : Nat} (hf : 2 ≤ f)
    (K : Set (ZMod (2 * f))) (hK : ∀ i, i ∈ K ↔ i + f ∉ K)
    (a : ZMod (2 * f)) :
    shiftedNiveauTwoSet hf (niveauOneSetAtShift hf K a) a = K := by
  letI : NeZero (2 * f) := ⟨by omega⟩
  letI : NeZero f := ⟨by omega⟩
  ext i
  by_cases hhalf : (i - a).val < f
  · simp only [mem_shiftedNiveauTwoSet, hhalf, if_true,
      niveauOneSetAtShift, Set.mem_setOf_eq]
    rw [shiftedFirstLift_periodicIndex_eq hf a i hhalf]
  · have hindex : i + f - a = (i - a) + f := by ring
    have hshift : (i + f - a).val < f := by
      rw [hindex, doubledAddHalf_val hf, if_neg hhalf]
      have hlt := ZMod.val_lt (i - a)
      omega
    have hlift := shiftedFirstLift_periodicIndex_eq hf a (i + f) hshift
    rw [periodicIndex_add_half hf] at hlift
    simp only [mem_shiftedNiveauTwoSet, hhalf, if_false,
      niveauOneSetAtShift, Set.mem_setOf_eq]
    rw [hlift]
    exact (hK i).symm

/-- The profile sign of the shifted doubled set is the original niveau-one
sign multiplied by the shifted sheet sign. -/
theorem shiftedNiveauTwoSet_sign {f : Nat} (hf : 2 ≤ f)
    (J : Set (ZMod f)) (a i : ZMod (2 * f)) :
    (Profile.niveauTwo (shiftedNiveauTwoSet hf J a)
      (shiftedNiveauTwoSet_complementary hf J a)).sign i =
      shiftedDoubledSheetSign a i *
        (Profile.niveauOne J).sign (periodicIndex hf i) := by
  classical
  by_cases hhalf : (i - a).val < f
  · by_cases hmem : periodicIndex hf i ∈ J
    · have hiK : i ∈ shiftedNiveauTwoSet hf J a :=
        (mem_shiftedNiveauTwoSet hf J a i).2 (if_pos hhalf ▸ hmem)
      simp [shiftedDoubledSheetSign, doubledSheetSign,
        Profile.sign, Profile.indicator, Profile.Contains, Profile.set,
        hiK, hhalf, hmem]
    · have hiK : i ∉ shiftedNiveauTwoSet hf J a := by
        rw [mem_shiftedNiveauTwoSet, if_pos hhalf]
        exact hmem
      simp [shiftedDoubledSheetSign, doubledSheetSign,
        Profile.sign, Profile.indicator, Profile.Contains, Profile.set,
        hiK, hhalf, hmem]
  · by_cases hmem : periodicIndex hf i ∈ J
    · have hiK : i ∉ shiftedNiveauTwoSet hf J a := by
        rw [mem_shiftedNiveauTwoSet, if_neg hhalf]
        simp [hmem]
      simp [shiftedDoubledSheetSign, doubledSheetSign,
        Profile.sign, Profile.indicator, Profile.Contains, Profile.set,
        hiK, hhalf, hmem]
    · have hiK : i ∈ shiftedNiveauTwoSet hf J a := by
        rw [mem_shiftedNiveauTwoSet, if_neg hhalf]
        exact hmem
      simp [shiftedDoubledSheetSign, doubledSheetSign,
        Profile.sign, Profile.indicator, Profile.Contains, Profile.set,
        hiK, hhalf, hmem]

/-- A cyclic carry spliced with its negative across the translated seams. -/
noncomputable def shiftedDoubledCarry {f : Nat} (hf : 2 ≤ f)
    (a : ZMod (2 * f)) (y : ZMod f → Int) (i : ZMod (2 * f)) : Int :=
  shiftedDoubledSheetSign a i * y (periodicIndex hf i)

/-- The shifted niveau-two input is the periodically reduced niveau-one input
multiplied by the shifted sheet sign. -/
theorem shiftedNiveauTwoScalarCarryInput {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (J : Set (ZMod f))
    (a i : ZMod (2 * f)) :
    niveauTwoScalarCarryInput hf sigma (shiftedNiveauTwoSet hf J a)
        (shiftedNiveauTwoSet_complementary hf J a) i =
      shiftedDoubledSheetSign a i *
        niveauOneScalarCarryInput sigma J (periodicIndex hf i) := by
  rw [niveauTwoScalarCarryInput, shiftedNiveauTwoSet_sign]
  simp only [PhantomWeight.periodicU, niveauOneScalarCarryInput]
  ring

/-- Away from a translated seam, the shifted sheet sign is unchanged by the
predecessor. -/
theorem shiftedDoubledSheetSign_sub_one_eq_of_periodicIndex_ne {f : Nat}
    (hf : 2 ≤ f) (a i : ZMod (2 * f))
    (hperiodic : periodicIndex hf i ≠ periodicIndex hf a) :
    shiftedDoubledSheetSign a (i - 1) =
      shiftedDoubledSheetSign a i := by
  have hindex : i - 1 - a = (i - a) - 1 := by ring
  simp only [shiftedDoubledSheetSign, hindex]
  apply doubledSheetSign_sub_one_eq_of_periodicIndex_ne_zero hf
  have hreduce : periodicIndex hf (i - a) =
      periodicIndex hf i - periodicIndex hf a := by
    rw [periodicIndex_eq_castHom, periodicIndex_eq_castHom,
      periodicIndex_eq_castHom]
    simp
  rw [hreduce]
  exact sub_ne_zero.mpr hperiodic

/-- Splicing a niveau-one carry at a zero predecessor gives the doubled carry
equation for the shifted niveau-two profile. -/
-- KLSposet.shiftedDoubledCarry_carryEquation formalizes \label{eq:niveau2-scalar} in poset.tex.
theorem shiftedDoubledCarry_carryEquation {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (J : Set (ZMod f))
    (a : ZMod (2 * f)) (y : ZMod f → Int)
    (hy : CarryEquation p (niveauOneScalarCarryInput sigma J) y)
    (hyzero : y (periodicIndex hf a - 1) = 0) :
    CarryEquation p
      (niveauTwoScalarCarryInput hf sigma (shiftedNiveauTwoSet hf J a)
        (shiftedNiveauTwoSet_complementary hf J a))
      (shiftedDoubledCarry hf a y) := by
  intro i
  rw [shiftedNiveauTwoScalarCarryInput]
  rw [hy (periodicIndex hf i)]
  simp only [shiftedDoubledCarry, periodicIndex_sub_one]
  have hpred :
      shiftedDoubledSheetSign a (i - 1) *
          y (periodicIndex hf i - 1) =
        shiftedDoubledSheetSign a i * y (periodicIndex hf i - 1) := by
    by_cases hperiodic : periodicIndex hf i = periodicIndex hf a
    · rw [hperiodic, hyzero]
      ring
    · rw [shiftedDoubledSheetSign_sub_one_eq_of_periodicIndex_ne
        hf a i hperiodic]
  rw [hpred]
  ring

/-- Lifting the successor of a niveau-one index to the doubled cycle makes
that index the predecessor of the translated seam. -/
theorem periodicIndex_lift_succ_sub_one {f : Nat} (hf : 2 ≤ f)
    (z : ZMod f) :
    periodicIndex hf (((z.val + 1 : Nat) : ZMod (2 * f))) - 1 = z := by
  letI : NeZero f := ⟨by omega⟩
  rw [periodicIndex_eq_castHom]
  simp only [map_natCast]
  change ((z.val + 1 : Nat) : ZMod f) - 1 = z
  simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
    ZMod.natCast_zmod_val z

/-- The manuscript's doubled scalar carry equation, with the seam placed just
after any chosen zero coordinate of the niveau-one carry. -/
-- KLSposet.niveauOneScalarCarry_zero_splice formalizes \label{eq:niveau2-scalar} in poset.tex.
theorem niveauOneScalarCarry_zero_splice {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (J : Set (ZMod f))
    (y : ZMod f → Int)
    (hy : CarryEquation p (niveauOneScalarCarryInput sigma J) y)
    (z : ZMod f) (hyzero : y z = 0) :
    CarryEquation p
      (niveauTwoScalarCarryInput hf sigma
        (shiftedNiveauTwoSet hf J
          ((z.val + 1 : Nat) : ZMod (2 * f)))
        (shiftedNiveauTwoSet_complementary hf J
          ((z.val + 1 : Nat) : ZMod (2 * f))))
      (shiftedDoubledCarry hf
        ((z.val + 1 : Nat) : ZMod (2 * f)) y) := by
  apply shiftedDoubledCarry_carryEquation hf sigma J
    ((z.val + 1 : Nat) : ZMod (2 * f)) y hy
  rw [periodicIndex_lift_succ_sub_one hf z]
  exact hyzero

/-- Any cyclic carry equation has zero weighted residue.  This is the
converse implication to the existence construction used earlier. -/
theorem translationExponent_eq_zero_of_carryEquation {p n : Nat}
    (hp : 2 ≤ p) (hn : 2 ≤ n) {y x : ZMod n → Int}
    (hx : CarryEquation p y x) :
    translationExponent p n hn y = 0 := by
  letI : NeZero n := ⟨by omega⟩
  classical
  rw [translationExponent]
  calc
    (∑ i, (y i : ZMod (p ^ n - 1)) * inversePower p n hn i) =
        ∑ i, (((p : Int) * x (i - 1) - x i : Int) :
          ZMod (p ^ n - 1)) * inversePower p n hn i := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hx i]
    _ = ∑ i, ((x (i - 1) : ZMod (p ^ n - 1)) *
          inversePower p n hn (i - 1) -
        (x i : ZMod (p ^ n - 1)) * inversePower p n hn i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
          have hsucc := inversePower_succ p n (by omega) hn (i - 1)
          have hindex : i - 1 + 1 = i := by ring
          rw [hindex] at hsucc
          rw [← hsucc]
          ring
    _ = 0 := by
      rw [Finset.sum_sub_distrib]
      have hreindex :
          (∑ i, (x (i - 1) : ZMod (p ^ n - 1)) *
            inversePower p n hn (i - 1)) =
          ∑ i, (x i : ZMod (p ^ n - 1)) * inversePower p n hn i := by
        simpa using (Equiv.sum_comp (Equiv.subRight (1 : ZMod n))
          (fun i : ZMod n => (x i : ZMod (p ^ n - 1)) *
            inversePower p n hn i))
      rw [hreindex, sub_self]

/-- The difference between the selected doubled exponent and the periodic
lift of the selected niveau-one exponent, before taking its weighted sum. -/
noncomputable def shiftedNiveauTwoProfileHalfDifference {p f : Nat}
    (hf : 2 ≤ f) (sigma : PhantomWeight p f) (J : Set (ZMod f))
    (a i : ZMod (2 * f)) : Int :=
  (((Profile.niveauTwo (shiftedNiveauTwoSet hf J a)
      (shiftedNiveauTwoSet_complementary hf J a)).indicator i : Int) -
    ((Profile.niveauOne J).indicator (periodicIndex hf i) : Int)) *
      (sigma.periodicU hf i : Int)

/-- The original carry restricted to the translated sheet on which the
doubled profile uses the complementary niveau-one profile. -/
noncomputable def shiftedDoubledHalfCarry {f : Nat} (hf : 2 ≤ f)
    (a : ZMod (2 * f)) (y : ZMod f → Int) (i : ZMod (2 * f)) : Int :=
  if (i - a).val < f then 0 else y (periodicIndex hf i)

/-- Truncation of a doubled carry to the second translated half-cycle, with
the sign reversed there. -/
noncomputable def reverseShiftedDoubledHalfCarry {f : Nat}
    (a : ZMod (2 * f)) (y : ZMod (2 * f) → Int)
    (i : ZMod (2 * f)) : Int :=
  if (i - a).val < f then 0 else -y i

/-- On the first translated sheet the exponent difference vanishes; on the
other sheet it is precisely the signed niveau-one scalar input. -/
theorem shiftedNiveauTwoProfileHalfDifference_apply {p f : Nat}
    (hf : 2 ≤ f) (sigma : PhantomWeight p f) (J : Set (ZMod f))
    (a i : ZMod (2 * f)) :
    shiftedNiveauTwoProfileHalfDifference hf sigma J a i =
      if (i - a).val < f then 0
      else niveauOneScalarCarryInput sigma J (periodicIndex hf i) := by
  classical
  by_cases hhalf : (i - a).val < f
  · by_cases hmem : periodicIndex hf i ∈ J
    · have hiK : i ∈ shiftedNiveauTwoSet hf J a :=
        (mem_shiftedNiveauTwoSet hf J a i).2 (if_pos hhalf ▸ hmem)
      simp [shiftedNiveauTwoProfileHalfDifference, hhalf, hmem, hiK,
        Profile.indicator, Profile.Contains, Profile.set]
    · have hiK : i ∉ shiftedNiveauTwoSet hf J a := by
        rw [mem_shiftedNiveauTwoSet, if_pos hhalf]
        exact hmem
      simp [shiftedNiveauTwoProfileHalfDifference, hhalf, hmem, hiK,
        Profile.indicator, Profile.Contains, Profile.set]
  · by_cases hmem : periodicIndex hf i ∈ J
    · have hiK : i ∉ shiftedNiveauTwoSet hf J a := by
        rw [mem_shiftedNiveauTwoSet, if_neg hhalf]
        simp [hmem]
      simp [shiftedNiveauTwoProfileHalfDifference, hhalf, hmem, hiK,
        Profile.indicator, Profile.Contains, Profile.set,
        niveauOneScalarCarryInput, Profile.sign, PhantomWeight.periodicU]
    · have hiK : i ∈ shiftedNiveauTwoSet hf J a := by
        rw [mem_shiftedNiveauTwoSet, if_neg hhalf]
        exact hmem
      simp [shiftedNiveauTwoProfileHalfDifference, hhalf, hmem, hiK,
        Profile.indicator, Profile.Contains, Profile.set,
        niveauOneScalarCarryInput, Profile.sign, PhantomWeight.periodicU]

/-- If an anti-periodic doubled scalar carry vanishes immediately before a
translated seam, truncating it to the other half-cycle is a carry for the
difference between the doubled selected exponent and the canonical
niveau-one lift. -/
theorem reverseShiftedDoubledHalfCarry_carryEquation {p f : Nat}
    (hf : 2 ≤ f) (sigma : PhantomWeight p f) (J : Set (ZMod f))
    (a : ZMod (2 * f)) (y : ZMod (2 * f) → Int)
    (hy : CarryEquation p
      (niveauTwoScalarCarryInput hf sigma (shiftedNiveauTwoSet hf J a)
        (shiftedNiveauTwoSet_complementary hf J a)) y)
    (hyAnti : ∀ i, y (i + f) = -y i)
    (hyzero : y (a - 1) = 0) :
    CarryEquation p (shiftedNiveauTwoProfileHalfDifference hf sigma J a)
      (reverseShiftedDoubledHalfCarry a y) := by
  letI : NeZero (2 * f) := ⟨by omega⟩
  letI : NeZero f := ⟨by omega⟩
  intro i
  rw [shiftedNiveauTwoProfileHalfDifference_apply]
  have heq := hy i
  rw [shiftedNiveauTwoScalarCarryInput] at heq
  by_cases hhalf : (i - a).val < f
  · rw [if_pos hhalf]
    by_cases hpred : (i - 1 - a).val < f
    · simp [reverseShiftedDoubledHalfCarry, hhalf, hpred]
    · have hperiodic : periodicIndex hf i = periodicIndex hf a := by
        by_contra hne
        have hsign := shiftedDoubledSheetSign_sub_one_eq_of_periodicIndex_ne
          hf a i hne
        simp [shiftedDoubledSheetSign, doubledSheetSign, hhalf, hpred] at hsign
      have hiLift := shiftedFirstLift_periodicIndex_eq hf a i hhalf
      have haHalf : (a - a).val < f := by simp; omega
      have haLift := shiftedFirstLift_periodicIndex_eq hf a a haHalf
      have hia : i = a := by
        calc
          i = shiftedFirstLift hf a (periodicIndex hf i) := hiLift.symm
          _ = shiftedFirstLift hf a (periodicIndex hf a) := by rw [hperiodic]
          _ = a := haLift
      subst i
      simp only [reverseShiftedDoubledHalfCarry]
      rw [if_neg hpred, if_pos haHalf, hyzero]
      ring
  · rw [if_neg hhalf]
    by_cases hpred : (i - 1 - a).val < f
    · have hperiodic : periodicIndex hf i = periodicIndex hf a := by
        by_contra hne
        have hsign := shiftedDoubledSheetSign_sub_one_eq_of_periodicIndex_ne
          hf a i hne
        simp [shiftedDoubledSheetSign, doubledSheetSign, hhalf, hpred] at hsign
      have hindex : i + f - a = (i - a) + f := by ring
      have hshift : (i + f - a).val < f := by
        rw [hindex, doubledAddHalf_val hf, if_neg hhalf]
        have hlt := ZMod.val_lt (i - a)
        omega
      have hiLift := shiftedFirstLift_periodicIndex_eq hf a (i + f) hshift
      rw [periodicIndex_add_half hf, hperiodic] at hiLift
      have haHalf : (a - a).val < f := by simp; omega
      have haLift := shiftedFirstLift_periodicIndex_eq hf a a haHalf
      have hia : i + f = a := by
        calc
          i + f = shiftedFirstLift hf a (periodicIndex hf a) := hiLift.symm
          _ = a := haLift
      have hpredzero : y (i - 1) = 0 := by
        have hanti := hyAnti (i - 1)
        have hindexPred : i - 1 + f = a - 1 := by rw [← hia]; ring
        rw [hindexPred, hyzero] at hanti
        omega
      simp [shiftedDoubledSheetSign, doubledSheetSign, hhalf] at heq
      rw [hpredzero] at heq
      simp [reverseShiftedDoubledHalfCarry, hhalf, hpred]
      ring_nf at heq
      linarith
    · simp [shiftedDoubledSheetSign, doubledSheetSign, hhalf] at heq
      simp [reverseShiftedDoubledHalfCarry, hhalf, hpred]
      linarith

/-- Truncating a carry at a zero seam gives a carry for the half-sheet
exponent difference. -/
theorem shiftedDoubledHalfCarry_carryEquation {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (J : Set (ZMod f))
    (a : ZMod (2 * f)) (y : ZMod f → Int)
    (hy : CarryEquation p (niveauOneScalarCarryInput sigma J) y)
    (hyzero : y (periodicIndex hf a - 1) = 0) :
    CarryEquation p (shiftedNiveauTwoProfileHalfDifference hf sigma J a)
      (shiftedDoubledHalfCarry hf a y) := by
  intro i
  rw [shiftedNiveauTwoProfileHalfDifference_apply]
  rw [hy (periodicIndex hf i)]
  simp only [shiftedDoubledHalfCarry, periodicIndex_sub_one]
  have hpred :
      (if (i - 1 - a).val < f then 0 else y (periodicIndex hf i - 1)) =
      (if (i - a).val < f then 0 else y (periodicIndex hf i - 1)) := by
    by_cases hperiodic : periodicIndex hf i = periodicIndex hf a
    · rw [hperiodic, hyzero]
      simp
    · have hsign := shiftedDoubledSheetSign_sub_one_eq_of_periodicIndex_ne
          hf a i hperiodic
      simp only [shiftedDoubledSheetSign, doubledSheetSign] at hsign
      split_ifs at hsign ⊢ <;> norm_num at hsign ⊢
  rw [hpred]
  split_ifs <;> ring

/-- The weighted half-sheet difference is exactly the difference between the
selected niveau-two profile sum and the canonical lift of the selected
niveau-one profile sum. -/
theorem shiftedNiveauTwoProfileHalfDifference_translationExponent
    {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (J : Set (ZMod f))
    (a : ZMod (2 * f)) :
    translationExponent p (2 * f) (by omega)
        (shiftedNiveauTwoProfileHalfDifference hf sigma J a) =
      niveauTwoProfileSum hf sigma (shiftedNiveauTwoSet hf J a) -
        liftQPlusOne p f (niveauOneProfileSum hf sigma J) := by
  have hfun : shiftedNiveauTwoProfileHalfDifference hf sigma J a = fun i =>
      (((Profile.niveauTwo (shiftedNiveauTwoSet hf J a)
        (shiftedNiveauTwoSet_complementary hf J a)).indicator i : Int) *
          (sigma.periodicU hf i : Int)) -
      periodicExtend hf (fun j =>
        ((Profile.niveauOne J).indicator j : Int) * (sigma.u j : Int)) i := by
    funext i
    simp only [shiftedNiveauTwoProfileHalfDifference, periodicExtend,
      PhantomWeight.periodicU]
    ring
  rw [hfun]
  calc
    translationExponent p (2 * f) (by omega) (fun i =>
        (((Profile.niveauTwo (shiftedNiveauTwoSet hf J a)
          (shiftedNiveauTwoSet_complementary hf J a)).indicator i : Int) *
            (sigma.periodicU hf i : Int)) -
        periodicExtend hf (fun j =>
          ((Profile.niveauOne J).indicator j : Int) * (sigma.u j : Int)) i) =
      translationExponent p (2 * f) (by omega) (fun i =>
        ((Profile.niveauTwo (shiftedNiveauTwoSet hf J a)
          (shiftedNiveauTwoSet_complementary hf J a)).indicator i : Int) *
            (sigma.periodicU hf i : Int)) -
      translationExponent p (2 * f) (by omega)
        (periodicExtend hf (fun j =>
          ((Profile.niveauOne J).indicator j : Int) * (sigma.u j : Int))) := by
          simp only [translationExponent, Int.cast_sub, sub_mul,
            Finset.sum_sub_distrib]
    _ = niveauTwoProfileSum hf sigma (shiftedNiveauTwoSet hf J a) -
        liftQPlusOne p f (niveauOneProfileSum hf sigma J) := by
      rw [translationExponent_niveauTwo_indicator,
        translationExponent_periodicExtend hp hf,
        translationExponent_niveauOne_indicator]

/-- At a zero seam, the selected exponent of the constructed niveau-two
profile is the canonical lift of the selected niveau-one exponent. -/
theorem shiftedNiveauTwoProfileSum_eq_lift {p f : Nat}
    (hp : 2 ≤ p) (hf : 2 ≤ f) (sigma : PhantomWeight p f)
    (J : Set (ZMod f)) (a : ZMod (2 * f)) (y : ZMod f → Int)
    (hy : CarryEquation p (niveauOneScalarCarryInput sigma J) y)
    (hyzero : y (periodicIndex hf a - 1) = 0) :
    niveauTwoProfileSum hf sigma (shiftedNiveauTwoSet hf J a) =
      liftQPlusOne p f (niveauOneProfileSum hf sigma J) := by
  apply sub_eq_zero.mp
  rw [← shiftedNiveauTwoProfileHalfDifference_translationExponent hp hf]
  exact translationExponent_eq_zero_of_carryEquation hp (by omega)
    (shiftedDoubledHalfCarry_carryEquation hf sigma J a y hy hyzero)

/-- The reverse half-cycle truncation gives the same canonical lift identity
starting from a doubled anti-periodic carry. -/
theorem shiftedNiveauTwoProfileSum_eq_lift_of_reverseCarry {p f : Nat}
    (hp : 2 ≤ p) (hf : 2 ≤ f) (sigma : PhantomWeight p f)
    (J : Set (ZMod f)) (a : ZMod (2 * f))
    (y : ZMod (2 * f) → Int)
    (hy : CarryEquation p
      (niveauTwoScalarCarryInput hf sigma (shiftedNiveauTwoSet hf J a)
        (shiftedNiveauTwoSet_complementary hf J a)) y)
    (hyAnti : ∀ i, y (i + f) = -y i)
    (hyzero : y (a - 1) = 0) :
    niveauTwoProfileSum hf sigma (shiftedNiveauTwoSet hf J a) =
      liftQPlusOne p f (niveauOneProfileSum hf sigma J) := by
  apply sub_eq_zero.mp
  rw [← shiftedNiveauTwoProfileHalfDifference_translationExponent hp hf]
  exact translationExponent_eq_zero_of_carryEquation hp (by omega)
    (reverseShiftedDoubledHalfCarry_carryEquation hf sigma J a y hy
      hyAnti hyzero)

/-- Complementing the niveau-one profile complements its shifted doubled
profile. -/
theorem shiftedNiveauTwoSet_compl {f : Nat} (hf : 2 ≤ f)
    (J : Set (ZMod f)) (a : ZMod (2 * f)) :
    (shiftedNiveauTwoSet hf J a)ᶜ = shiftedNiveauTwoSet hf Jᶜ a := by
  ext i
  rw [Set.mem_compl_iff]
  simp only [mem_shiftedNiveauTwoSet, Set.mem_compl_iff]
  split_ifs <;> simp

/-- Complementing a niveau-one profile negates its scalar carry input. -/
theorem niveauOneScalarCarryInput_compl {p f : Nat}
    (sigma : PhantomWeight p f) (J : Set (ZMod f)) :
    niveauOneScalarCarryInput sigma Jᶜ =
      -niveauOneScalarCarryInput sigma J := by
  funext i
  classical
  by_cases hmem : i ∈ J <;>
    simp [niveauOneScalarCarryInput, Profile.sign, Profile.indicator,
      Profile.Contains, Profile.set, hmem]

/-- Negating both functions preserves a carry equation. -/
theorem carryEquation_neg {p n : Nat} {y x : ZMod n → Int}
    (h : CarryEquation p y x) : CarryEquation p (-y) (-x) := by
  intro i
  simp only [Pi.neg_apply]
  rw [h i]
  ring

/-- A noncritical scalar niveau-one pair has an equal niveau-two witness. -/
-- KLSposet.noncritical_niveauTwoProfileCharacterPair_eq_niveauOne formalizes \label{prop:niveau-2} in poset.tex.
theorem noncritical_niveauTwoProfileCharacterPair_eq_niveauOne
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 3 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma : PhantomWeight p f) (J : Set (ZMod f))
    (hscalar :
      (profileCharacterPair (by omega) hf chars sigma (.niveauOne J)).IsScalar)
    (hcritical : sigma ≠ PhantomWeight.critical p f sigma.t) :
    ∃ (K : Set (ZMod (2 * f)))
        (hK : ∀ i, i ∈ K ↔ i + f ∉ K),
      profileCharacterPair (by omega) hf chars sigma (.niveauTwo K hK) =
        profileCharacterPair (by omega) hf chars sigma (.niveauOne J) := by
  rcases niveauOneScalarCarry hp hf chars sigma J hscalar with
    ⟨y, ⟨hy, hyBound⟩, _⟩
  rcases niveauOneScalarCarry_has_zero_of_ne_critical hp sigma J hy hyBound
      hcritical with ⟨z, hyzero⟩
  let a : ZMod (2 * f) := (z.val + 1 : Nat)
  let K : Set (ZMod (2 * f)) := shiftedNiveauTwoSet hf J a
  let hK : ∀ i, i ∈ K ↔ i + f ∉ K :=
    shiftedNiveauTwoSet_complementary hf J a
  refine ⟨K, hK, ?_⟩
  have hseam : y (periodicIndex hf a - 1) = 0 := by
    dsimp only [a]
    rw [periodicIndex_lift_succ_sub_one hf z]
    exact hyzero
  have hsum : niveauTwoProfileSum hf sigma K =
      liftQPlusOne p f (niveauOneProfileSum hf sigma J) := by
    exact shiftedNiveauTwoProfileSum_eq_lift (by omega) hf sigma J a y hy hseam
  have hyCompl : CarryEquation p (niveauOneScalarCarryInput sigma Jᶜ) (-y) := by
    rw [niveauOneScalarCarryInput_compl]
    exact carryEquation_neg hy
  have hseamCompl : (-y) (periodicIndex hf a - 1) = 0 := by
    simp [hseam]
  have hsumCompl : niveauTwoProfileSum hf sigma Kᶜ =
      liftQPlusOne p f (niveauOneProfileSum hf sigma Jᶜ) := by
    rw [show Kᶜ = shiftedNiveauTwoSet hf Jᶜ a by
      dsimp only [K]
      exact shiftedNiveauTwoSet_compl hf J a]
    exact shiftedNiveauTwoProfileSum_eq_lift (by omega) hf sigma Jᶜ a (-y)
      hyCompl hseamCompl
  rw [profileCharacterPair_eq_realize_exponents,
    profileCharacterPair_eq_realize_exponents]
  simp only [profileCharacterExponents, realizeOrderedCharacterExponents,
    OrderedCharacterPair.mk.injEq]
  constructor
  · change niveauTwoExponentCharacter (by omega) hf chars
        (liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma K) =
      niveauOneExponentCharacter (by omega) hf chars
        (sigma.t + niveauOneProfileSum hf sigma J)
    rw [niveauOneExponentCharacter_eq_niveauTwo_liftQPlusOne, hsum,
      liftQPlusOne_add (by omega) hf]
  · change niveauTwoExponentCharacter (by omega) hf chars
        (liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma Kᶜ) =
      niveauOneExponentCharacter (by omega) hf chars
        (sigma.t + niveauOneProfileSum hf sigma Jᶜ)
    rw [niveauOneExponentCharacter_eq_niveauTwo_liftQPlusOne, hsumCompl,
      liftQPlusOne_add (by omega) hf]

/-- Every scalar niveau-two witness for a phantom weight has a niveau-one
witness for the same weight and the same actual ordered character pair.  This
is the scalar exception in the manuscript's same-niveau remark. -/
-- KLSposet.scalar_niveauOneProfileCharacterPair_eq_niveauTwo formalizes \label{rem:same-f} in poset.tex.
theorem scalar_niveauOneProfileCharacterPair_eq_niveauTwo
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 3 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma : PhantomWeight p f) (K : Set (ZMod (2 * f)))
    (hK : ∀ i, i ∈ K ↔ i + f ∉ K)
    (hscalar :
      (profileCharacterPair (by omega) hf chars sigma (.niveauTwo K hK)).IsScalar) :
    ∃ J : Set (ZMod f),
      profileCharacterPair (by omega) hf chars sigma (.niveauOne J) =
        profileCharacterPair (by omega) hf chars sigma (.niveauTwo K hK) := by
  rcases niveauTwoScalarCarry hp hf chars sigma K hK hscalar with
    ⟨y, ⟨hy, hyAnti, hyBound⟩, _⟩
  rcases niveauTwoScalarCarry_has_zero (by omega) hf sigma K hK hy hyAnti
      hyBound with ⟨z, hyzero⟩
  let a : ZMod (2 * f) := z + 1
  let J : Set (ZMod f) := niveauOneSetAtShift hf K a
  have hset : shiftedNiveauTwoSet hf J a = K := by
    dsimp only [J]
    exact shiftedNiveauTwoSet_niveauOneSetAtShift hf K hK a
  have hseam : y (a - 1) = 0 := by
    simpa [a] using hyzero
  have hyShift : CarryEquation p
      (niveauTwoScalarCarryInput hf sigma (shiftedNiveauTwoSet hf J a)
        (shiftedNiveauTwoSet_complementary hf J a)) y := by
    rw [niveauTwoScalarCarryInput_congr hf sigma
      (shiftedNiveauTwoSet hf J a) K
      (shiftedNiveauTwoSet_complementary hf J a) hK hset]
    exact hy
  have hsumShift :
      niveauTwoProfileSum hf sigma (shiftedNiveauTwoSet hf J a) =
        liftQPlusOne p f (niveauOneProfileSum hf sigma J) :=
    shiftedNiveauTwoProfileSum_eq_lift_of_reverseCarry (by omega) hf sigma
      J a y hyShift hyAnti hseam
  have hsum : niveauTwoProfileSum hf sigma K =
      liftQPlusOne p f (niveauOneProfileSum hf sigma J) := by
    simpa only [hset] using hsumShift
  have hinputCompl :
      niveauTwoScalarCarryInput hf sigma (shiftedNiveauTwoSet hf Jᶜ a)
          (shiftedNiveauTwoSet_complementary hf Jᶜ a) =
        -niveauTwoScalarCarryInput hf sigma (shiftedNiveauTwoSet hf J a)
          (shiftedNiveauTwoSet_complementary hf J a) := by
    funext i
    rw [shiftedNiveauTwoScalarCarryInput]
    simp only [Pi.neg_apply]
    rw [shiftedNiveauTwoScalarCarryInput, niveauOneScalarCarryInput_compl]
    simp
  have hyCompl : CarryEquation p
      (niveauTwoScalarCarryInput hf sigma (shiftedNiveauTwoSet hf Jᶜ a)
        (shiftedNiveauTwoSet_complementary hf Jᶜ a)) (-y) := by
    rw [hinputCompl]
    exact carryEquation_neg hyShift
  have hyAntiCompl : ∀ i, (-y) (i + f) = -(-y) i := by
    intro i
    simp only [Pi.neg_apply]
    rw [hyAnti]
  have hseamCompl : (-y) (a - 1) = 0 := by simp [hseam]
  have hsumComplShift :
      niveauTwoProfileSum hf sigma (shiftedNiveauTwoSet hf Jᶜ a) =
        liftQPlusOne p f (niveauOneProfileSum hf sigma Jᶜ) :=
    shiftedNiveauTwoProfileSum_eq_lift_of_reverseCarry (by omega) hf sigma
      Jᶜ a (-y) hyCompl hyAntiCompl hseamCompl
  have hsetCompl : shiftedNiveauTwoSet hf Jᶜ a = Kᶜ := by
    calc
      shiftedNiveauTwoSet hf Jᶜ a =
          (shiftedNiveauTwoSet hf J a)ᶜ :=
        (shiftedNiveauTwoSet_compl hf J a).symm
      _ = Kᶜ := congrArg (fun S : Set (ZMod (2 * f)) => Sᶜ) hset
  have hsumCompl : niveauTwoProfileSum hf sigma Kᶜ =
      liftQPlusOne p f (niveauOneProfileSum hf sigma Jᶜ) := by
    simpa only [hsetCompl] using hsumComplShift
  refine ⟨J, ?_⟩
  rw [profileCharacterPair_eq_realize_exponents,
    profileCharacterPair_eq_realize_exponents]
  simp only [profileCharacterExponents, realizeOrderedCharacterExponents,
    OrderedCharacterPair.mk.injEq]
  constructor
  · change niveauOneExponentCharacter (by omega) hf chars
        (sigma.t + niveauOneProfileSum hf sigma J) =
      niveauTwoExponentCharacter (by omega) hf chars
        (liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma K)
    rw [niveauOneExponentCharacter_eq_niveauTwo_liftQPlusOne, hsum,
      liftQPlusOne_add (by omega) hf]
  · change niveauOneExponentCharacter (by omega) hf chars
        (sigma.t + niveauOneProfileSum hf sigma Jᶜ) =
      niveauTwoExponentCharacter (by omega) hf chars
        (liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma Kᶜ)
    rw [niveauOneExponentCharacter_eq_niveauTwo_liftQPlusOne, hsumCompl,
      liftQPlusOne_add (by omega) hf]

/-- Every niveau-two profile pair for the critical phantom weight is
non-scalar. -/
theorem critical_niveauTwoProfileCharacterPair_not_scalar {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hp : 3 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (t : ZMod (p ^ f - 1))
    (K : Set (ZMod (2 * f))) (hK : ∀ i, i ∈ K ↔ i + f ∉ K) :
    ¬ (profileCharacterPair (by omega) hf chars
      (PhantomWeight.critical p f t) (.niveauTwo K hK)).IsScalar := by
  intro hscalarK
  rcases niveauTwoScalarCarry hp hf chars (PhantomWeight.critical p f t)
      K hK hscalarK with ⟨y, hy, _⟩
  have hpInt : (3 : Int) ≤ (p : Int) := by exact_mod_cast hp
  have hpoint : ∀ i, y (i - 1) = y i ∧ |y i| = 1 := by
    intro i
    have heq := hy.1 i
    have hiBound := hy.2.2 i
    have hprevBound := hy.2.2 (i - 1)
    have hiRange := abs_le.mp hiBound
    have hprevRange := abs_le.mp hprevBound
    have hiCases : y i = -1 ∨ y i = 0 ∨ y i = 1 := by omega
    have hprevCases : y (i - 1) = -1 ∨ y (i - 1) = 0 ∨ y (i - 1) = 1 := by omega
    simp only [niveauTwoScalarCarryInput, PhantomWeight.periodicU,
      PhantomWeight.critical, PhantomWeight.constantWeight] at heq
    have hpSub : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
    rw [hpSub] at heq
    by_cases hi : i ∈ K
    · simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hi] at heq
      rcases hprevCases with hprev | hprev | hprev <;>
          rcases hiCases with hcurrent | hcurrent | hcurrent
      all_goals
        rw [hprev, hcurrent] at heq
        ring_nf at heq
        constructor
        · omega
        · simp [hcurrent] <;> omega
    · simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hi] at heq
      rcases hprevCases with hprev | hprev | hprev <;>
          rcases hiCases with hcurrent | hcurrent | hcurrent
      all_goals
        rw [hprev, hcurrent] at heq
        ring_nf at heq
        constructor
        · omega
        · simp [hcurrent] <;> omega
  have hconstant : ∀ i, y i = y 0 :=
    cyclicFunction_eq_const_of_pred_eq (by omega) fun i => (hpoint i).1
  have hshift := hconstant ((f : Nat) : ZMod (2 * f))
  have hanti := hy.2.1 (0 : ZMod (2 * f))
  simp only [zero_add] at hanti
  have hyzero : y 0 = 0 := by omega
  have hone := (hpoint 0).2
  rw [hyzero] at hone
  norm_num at hone

/-- Cross-niveau equality forces the niveau-two selected profile sum to
vanish after reduction modulo `p ^ f + 1`. -/
theorem niveauTwoProfileSum_reducesToPowerPlusOne_of_cross_pair_eq
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f) (J : Set (ZMod f))
    (K : Set (ZMod (2 * f))) (hK : ∀ i, i ∈ K ↔ i + f ∉ K)
    (hpair : profileCharacterPair hp hf chars sigma (.niveauOne J) =
      profileCharacterPair hp hf chars sigma' (.niveauTwo K hK)) :
    reduceNiveauTwoExponentToPowerPlusOne p f (by omega)
      (niveauTwoProfileSum hf sigma' K) = 0 := by
  have hcross := crossNiveauProfileCharacterExponents_eq_of_pair_eq
    hp hf chars sigma sigma' J K hK hpair
  have h := congrArg (reduceNiveauTwoExponentToPowerPlusOne p f (by omega))
    hcross.1
  simp only [map_add,
    reduceNiveauTwoExponentToPowerPlusOne_liftQPlusOne, zero_add] at h
  exact h.symm

/-- The selected profile sum of a critical target is the residue of its
integral selected-coordinate vector. -/
theorem critical_niveauTwoProfileSum_eq_translationExponent {p f : Nat}
    (hp : 3 ≤ p) (hf : 2 ≤ f) (t : ZMod (p ^ f - 1))
    (K : Set (ZMod (2 * f))) (hK : ∀ i, i ∈ K ↔ i + f ∉ K) :
    niveauTwoProfileSum hf (PhantomWeight.critical p f t) K =
      translationExponent p (2 * f) (by omega)
        (criticalNiveauTwoSelectedCoordinates (p := p) K hK) := by
  have hy : criticalNiveauTwoSelectedCoordinates (p := p) K hK =
      fun i ↦ ((Profile.niveauTwo K hK).indicator i : Int) *
        ((PhantomWeight.critical p f t).periodicU hf i : Int) := by
    funext i
    simp only [criticalNiveauTwoSelectedCoordinates, PhantomWeight.periodicU,
      PhantomWeight.critical, PhantomWeight.constantWeight]
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  rw [hy]
  exact (translationExponent_niveauTwo_indicator hf
    (PhantomWeight.critical p f t) K hK).symm

/-- Reduction modulo `p ^ f + 1` identifies a critical target profile sum
with `(p - 1)` times its signed-unit first-half weighted sum. -/
theorem reduce_critical_niveauTwoProfileSum_eq_signedWeightedSum
    {p f : Nat} (hp : 3 ≤ p) (hf : 2 ≤ f)
    (t : ZMod (p ^ f - 1)) (K : Set (ZMod (2 * f)))
    (hK : ∀ i, i ∈ K ↔ i + f ∉ K) :
    reduceNiveauTwoExponentToPowerPlusOne p f (by omega)
        (niveauTwoProfileSum hf (PhantomWeight.critical p f t) K) =
      (((p : Int) - 1) * manuscriptCyclicWeightedSum p f
        (criticalNiveauTwoFirstHalfSign hf K hK) : Int) := by
  let y := criticalNiveauTwoSelectedCoordinates (p := p) K hK
  have hprofile := critical_niveauTwoProfileSum_eq_translationExponent hp hf t K hK
  have hcast := manuscriptCyclicWeightedSum_cast (p := p) (by omega) y
  have hdecomp := criticalNiveauTwoSelectedWeightedSum_decomposition
    (p := p) hf K hK
  calc
    reduceNiveauTwoExponentToPowerPlusOne p f (by omega)
        (niveauTwoProfileSum hf (PhantomWeight.critical p f t) K) =
      reduceNiveauTwoExponentToPowerPlusOne p f (by omega)
        ((manuscriptCyclicWeightedSum p (2 * f) y : Int) :
          ZMod (p ^ (2 * f) - 1)) := by rw [hprofile, hcast]
    _ = ((manuscriptCyclicWeightedSum p (2 * f) y : Int) :
          ZMod (p ^ f + 1)) := by rw [map_intCast]
    _ = (((p : Int) - 1) * manuscriptCyclicWeightedSum p f
          (criticalNiveauTwoFirstHalfSign hf K hK) : Int) := by
      rw [hdecomp]
      push_cast
      have hmod : (p : ZMod (p ^ f + 1)) ^ f + 1 = 0 := by
        rw [← Nat.cast_pow]
        calc
          ((p ^ f : Nat) : ZMod (p ^ f + 1)) + 1 =
              ((p ^ f : Nat) : ZMod (p ^ f + 1)) +
                ((1 : Nat) : ZMod (p ^ f + 1)) := by norm_num
          _ = ((p ^ f + 1 : Nat) : ZMod (p ^ f + 1)) :=
            (Nat.cast_add (R := ZMod (p ^ f + 1)) (p ^ f) 1).symm
          _ = 0 := ZMod.natCast_self (p ^ f + 1)
      rw [hmod, zero_mul, zero_add]

/-- A critical target's niveau-two selected profile sum is nonzero after
reduction modulo `p ^ f + 1`. -/
theorem reduce_critical_niveauTwoProfileSum_ne_zero
    {p f : Nat} (hp : 3 ≤ p) (hf : 2 ≤ f)
    (t : ZMod (p ^ f - 1)) (K : Set (ZMod (2 * f)))
    (hK : ∀ i, i ∈ K ↔ i + f ∉ K) :
    reduceNiveauTwoExponentToPowerPlusOne p f (by omega)
        (niveauTwoProfileSum hf (PhantomWeight.critical p f t) K) ≠ 0 := by
  rw [reduce_critical_niveauTwoProfileSum_eq_signedWeightedSum hp hf t K hK]
  intro hzero
  have hnat := (ZMod.intCast_zmod_eq_zero_iff_dvd
    (((p : Int) - 1) * manuscriptCyclicWeightedSum p f
      (criticalNiveauTwoFirstHalfSign hf K hK)) (p ^ f + 1)).mp hzero
  have hint : ((p : Int) ^ f + 1) ∣
      ((p : Int) - 1) * manuscriptCyclicWeightedSum p f
        (criticalNiveauTwoFirstHalfSign hf K hK) := by
    norm_num at hnat ⊢
    exact hnat
  exact powerPlusOne_not_dvd_subOne_mul_signedUnitWeightedSum hp hf
    (criticalNiveauTwoFirstHalfSign hf K hK)
    (criticalNiveauTwoFirstHalfSign_eq_one_or_neg_one hf K hK) hint

/-- No niveau-one source profile pair equals a niveau-two profile pair of a
critical target. -/
theorem criticalTarget_crossNiveauProfileCharacterPair_ne
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 3 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma : PhantomWeight p f) (t : ZMod (p ^ f - 1))
    (J : Set (ZMod f)) (K : Set (ZMod (2 * f)))
    (hK : ∀ i, i ∈ K ↔ i + f ∉ K) :
    profileCharacterPair (by omega) hf chars sigma (.niveauOne J) ≠
      profileCharacterPair (by omega) hf chars
        (PhantomWeight.critical p f t) (.niveauTwo K hK) := by
  intro hpair
  exact reduce_critical_niveauTwoProfileSum_ne_zero hp hf t K hK
    (niveauTwoProfileSum_reducesToPowerPlusOne_of_cross_pair_eq
      (by omega) hf chars sigma (PhantomWeight.critical p f t) J K hK hpair)

/-- Containment in a critical target gives a niveau-one target witness for
every niveau-one source profile. -/
theorem criticalTarget_niveauOneProfileWitness_of_subset
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 3 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma : PhantomWeight p f) (t : ZMod (p ^ f - 1))
    (hsubset : semisimpleCharacterSet (by omega) hf chars sigma ⊆
      semisimpleCharacterSet (by omega) hf chars
        (PhantomWeight.critical p f t))
    (J : Set (ZMod f)) :
    ∃ K : Set (ZMod f),
      profileCharacterPair (by omega) hf chars sigma (.niveauOne J) =
        profileCharacterPair (by omega) hf chars
          (PhantomWeight.critical p f t) (.niveauOne K) := by
  have hsource : profileCharacterPair (by omega) hf chars sigma (.niveauOne J) ∈
      semisimpleCharacterSet (by omega) hf chars sigma := ⟨.niveauOne J, rfl⟩
  rcases hsubset hsource with ⟨P, hP⟩
  cases P with
  | niveauOne K => exact ⟨K, hP.symm⟩
  | niveauTwo K hK =>
      exact False.elim
        (criticalTarget_crossNiveauProfileCharacterPair_ne hp hf chars sigma t
          J K hK hP.symm)

/-- For a normalized critical target, raw character-set containment supplies
the empty and singleton niveau-one exponent witnesses used in the manuscript. -/
theorem criticalTarget_niveauOneExponentWitnesses_of_subset
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 3 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma : PhantomWeight p f)
    (hsubset : semisimpleCharacterSet (by omega) hf chars sigma ⊆
      semisimpleCharacterSet (by omega) hf chars
        (PhantomWeight.critical p f 0)) :
    (∃ K : Set (ZMod f), sigma.t =
        niveauOneProfileSum hf (PhantomWeight.critical p f 0) K) ∧
      ∀ j : ZMod f, ∃ K : Set (ZMod f),
        sigma.t + niveauOneProfileSum hf sigma {j} =
          niveauOneProfileSum hf (PhantomWeight.critical p f 0) K := by
  constructor
  · rcases criticalTarget_niveauOneProfileWitness_of_subset hp hf chars
        sigma 0 hsubset ∅ with ⟨K, hpair⟩
    refine ⟨K, ?_⟩
    have hexp := niveauOneProfileCharacterExponents_eq_of_pair_eq
      (by omega) hf chars sigma (PhantomWeight.critical p f 0) ∅ K hpair
    change OrderedCharacterExponents.niveauOne
        (sigma.t + niveauOneProfileSum hf sigma ∅)
        (sigma.t + niveauOneProfileSum hf sigma ∅ᶜ) =
      OrderedCharacterExponents.niveauOne
        (0 + niveauOneProfileSum hf (PhantomWeight.critical p f 0) K)
        (0 + niveauOneProfileSum hf (PhantomWeight.critical p f 0) Kᶜ) at hexp
    injection hexp with hleft _
    simpa [niveauOneProfileSum] using hleft
  · intro j
    rcases criticalTarget_niveauOneProfileWitness_of_subset hp hf chars
        sigma 0 hsubset {j} with ⟨K, hpair⟩
    refine ⟨K, ?_⟩
    have hexp := niveauOneProfileCharacterExponents_eq_of_pair_eq
      (by omega) hf chars sigma (PhantomWeight.critical p f 0) {j} K hpair
    change OrderedCharacterExponents.niveauOne
        (sigma.t + niveauOneProfileSum hf sigma {j})
        (sigma.t + niveauOneProfileSum hf sigma {j}ᶜ) =
      OrderedCharacterExponents.niveauOne
        (0 + niveauOneProfileSum hf (PhantomWeight.critical p f 0) K)
        (0 + niveauOneProfileSum hf (PhantomWeight.critical p f 0) Kᶜ) at hexp
    injection hexp with hleft _
    simpa using hleft

/-- No niveau-two profile for the critical phantom weight realizes a scalar
niveau-one character pair. -/
-- KLSposet.critical_niveauTwoProfileCharacterPair_ne_niveauOne formalizes \label{prop:niveau-2} in poset.tex.
theorem critical_niveauTwoProfileCharacterPair_ne_niveauOne {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hp : 3 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (t : ZMod (p ^ f - 1)) (J : Set (ZMod f))
    (hscalar :
      (profileCharacterPair (by omega) hf chars (PhantomWeight.critical p f t)
        (.niveauOne J)).IsScalar)
    (K : Set (ZMod (2 * f))) (hK : ∀ i, i ∈ K ↔ i + f ∉ K) :
    profileCharacterPair (by omega) hf chars (PhantomWeight.critical p f t)
        (.niveauTwo K hK) ≠
      profileCharacterPair (by omega) hf chars (PhantomWeight.critical p f t)
        (.niveauOne J) := by
  intro hpair
  have hscalarK :
      (profileCharacterPair (by omega) hf chars (PhantomWeight.critical p f t)
        (.niveauTwo K hK)).IsScalar := by
    rw [hpair]
    exact hscalar
  rcases niveauTwoScalarCarry hp hf chars (PhantomWeight.critical p f t)
      K hK hscalarK with ⟨y, hy, _⟩
  have hpInt : (3 : Int) ≤ (p : Int) := by exact_mod_cast hp
  have hpoint : ∀ i, y (i - 1) = y i ∧ |y i| = 1 := by
    intro i
    have heq := hy.1 i
    have hiBound := hy.2.2 i
    have hprevBound := hy.2.2 (i - 1)
    have hiRange := abs_le.mp hiBound
    have hprevRange := abs_le.mp hprevBound
    have hiCases : y i = -1 ∨ y i = 0 ∨ y i = 1 := by omega
    have hprevCases : y (i - 1) = -1 ∨ y (i - 1) = 0 ∨ y (i - 1) = 1 := by omega
    simp only [niveauTwoScalarCarryInput, PhantomWeight.periodicU,
      PhantomWeight.critical, PhantomWeight.constantWeight] at heq
    have hpSub : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
    rw [hpSub] at heq
    by_cases hi : i ∈ K
    · simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hi] at heq
      rcases hprevCases with hprev | hprev | hprev <;>
          rcases hiCases with hcurrent | hcurrent | hcurrent
      all_goals
        rw [hprev, hcurrent] at heq
        ring_nf at heq
        constructor
        · omega
        · simp [hcurrent] <;> omega
    · simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hi] at heq
      rcases hprevCases with hprev | hprev | hprev <;>
          rcases hiCases with hcurrent | hcurrent | hcurrent
      all_goals
        rw [hprev, hcurrent] at heq
        ring_nf at heq
        constructor
        · omega
        · simp [hcurrent] <;> omega
  have hconstant : ∀ i, y i = y 0 :=
    cyclicFunction_eq_const_of_pred_eq (by omega) fun i => (hpoint i).1
  have hshift := hconstant ((f : Nat) : ZMod (2 * f))
  have hanti := hy.2.1 (0 : ZMod (2 * f))
  simp only [zero_add] at hanti
  have hyzero : y 0 = 0 := by omega
  have hone := (hpoint 0).2
  rw [hyzero] at hone
  norm_num at hone

/-- The natural number represented by a finite string of base-`p` digits,
with the least significant digit at index zero. -/
def basePDigitValue (p f : Nat) (a : Fin f → Nat) : Nat :=
  ∑ i, a i * p ^ i.val

/-- Splitting off the least significant digit of a base-`p` expansion. -/
theorem basePDigitValue_succ (p n : Nat) (a : Fin (n + 1) → Nat) :
    basePDigitValue p (n + 1) a =
      a 0 + p * basePDigitValue p n (fun i ↦ a i.succ) := by
  classical
  rw [basePDigitValue, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, Nat.mul_one, Fin.val_succ,
    basePDigitValue, pow_succ]
  rw [Finset.mul_sum]
  apply congrArg (a 0 + ·)
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Bounded finite base-`p` expansions have unique digit strings. -/
theorem basePDigitValue_injective {p f : Nat} (hp : 1 ≤ p)
    (a b : Fin f → Nat) (ha : ∀ i, a i < p) (hb : ∀ i, b i < p)
    (hvalue : basePDigitValue p f a = basePDigitValue p f b) :
    a = b := by
  induction f with
  | zero =>
      funext i
      exact Fin.elim0 i
  | succ n ih =>
      rw [basePDigitValue_succ, basePDigitValue_succ] at hvalue
      have hmod := congrArg (fun m : Nat ↦ m % p) hvalue
      have hzero : a 0 = b 0 := by
        simpa [Nat.add_mod, Nat.mod_eq_of_lt (ha 0),
          Nat.mod_eq_of_lt (hb 0)] using hmod
      have hmul :
          p * basePDigitValue p n (fun i ↦ a i.succ) =
            p * basePDigitValue p n (fun i ↦ b i.succ) := by
        rw [hzero] at hvalue
        exact Nat.add_left_cancel hvalue
      have htail :
          basePDigitValue p n (fun i ↦ a i.succ) =
            basePDigitValue p n (fun i ↦ b i.succ) :=
        Nat.mul_left_cancel (by omega) hmul
      have hfun : (fun i : Fin n ↦ a i.succ) = (fun i : Fin n ↦ b i.succ) :=
        ih (fun i : Fin n ↦ a i.succ) (fun i : Fin n ↦ b i.succ)
          (fun i : Fin n ↦ ha i.succ) (fun i : Fin n ↦ hb i.succ) htail
      funext i
      refine Fin.cases hzero ?_ i
      intro j
      exact congrFun hfun j

/-- The bounded base-`p` digit congruence used in the proof of the critical
target proposition: if digits in `{0,1,2}` and `{0,1}` give congruent values
modulo `1 + p + ... + p^(f-1)`, then their pointwise difference is constant. -/
theorem basePDigitDifference_constant {p f : Nat} (hp : 3 ≤ p) (hf : 1 ≤ f)
    (a b : Fin f → Nat) (ha : ∀ i, a i ≤ 2) (hb : ∀ i, b i ≤ 1)
    (hcong : Nat.ModEq (basePDigitValue p f (fun _ ↦ 1))
      (basePDigitValue p f a) (basePDigitValue p f b)) :
    ∃ c : Int, ∀ i, (a i : Int) - (b i : Int) = c := by
  let M := basePDigitValue p f (fun _ ↦ 1)
  let A := basePDigitValue p f a
  let B := basePDigitValue p f b
  have hMpos : 0 < M := by
    let i0 : Fin f := ⟨0, by omega⟩
    have hle : 1 * p ^ i0.val ≤ ∑ i : Fin f, 1 * p ^ i.val :=
      Finset.single_le_sum (fun i _ ↦ Nat.zero_le (1 * p ^ i.val))
        (Finset.mem_univ i0)
    simpa [M, basePDigitValue, i0] using hle
  have hA_le : A ≤ 2 * M := by
    calc
      A ≤ basePDigitValue p f (fun _ ↦ 2) := by
        dsimp only [A]
        apply Finset.sum_le_sum
        intro i _
        exact Nat.mul_le_mul_right (p ^ i.val) (ha i)
      _ = 2 * M := by
        simp [M, basePDigitValue, Finset.mul_sum]
  have hB_le : B ≤ M := by
    dsimp only [B, M]
    apply Finset.sum_le_sum
    intro i _
    exact Nat.mul_le_mul_right (p ^ i.val) (hb i)
  have hdiv : (M : Int) ∣ (B : Int) - (A : Int) := by
    exact hcong.dvd
  rcases hdiv with ⟨k, hk⟩
  have hMposInt : (0 : Int) < (M : Int) := by exact_mod_cast hMpos
  have hA_nonneg : (0 : Int) ≤ (A : Int) := by positivity
  have hB_nonneg : (0 : Int) ≤ (B : Int) := by positivity
  have hA_le_int : (A : Int) ≤ 2 * (M : Int) := by exact_mod_cast hA_le
  have hB_le_int : (B : Int) ≤ (M : Int) := by exact_mod_cast hB_le
  have hkBounds : (-2 : Int) ≤ k ∧ k ≤ 1 := by
    constructor <;> nlinarith
  have hkCases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases hkCases with hkNegTwo | hkNegOne | hkZero | hkOne
  · rw [hkNegTwo] at hk
    norm_num at hk
    have hA : A = 2 * M := by omega
    have hB : B = 0 := by omega
    have haTwo : a = fun _ ↦ 2 := by
      apply basePDigitValue_injective (p := p) (f := f) (by omega) a (fun _ ↦ 2)
      · intro i
        have := ha i
        omega
      · intro i
        omega
      · simpa [A, M, basePDigitValue, Finset.mul_sum] using hA
    have hbZero : b = fun _ ↦ 0 := by
      apply basePDigitValue_injective (p := p) (f := f) (by omega) b (fun _ ↦ 0)
      · intro i
        have := hb i
        omega
      · intro i
        omega
      · simpa [B, basePDigitValue] using hB
    refine ⟨2, fun i ↦ ?_⟩
    rw [congrFun haTwo i, congrFun hbZero i]
    norm_num
  · rw [hkNegOne] at hk
    norm_num at hk
    have hA : A = B + M := by omega
    have hplusOne : basePDigitValue p f (fun i ↦ b i + 1) = B + M := by
      simp only [basePDigitValue, Nat.add_mul, Finset.sum_add_distrib,
        Nat.one_mul]
      change (∑ x, b x * p ^ x.val) + (∑ x : Fin f, p ^ x.val) =
        basePDigitValue p f b + basePDigitValue p f (fun _ ↦ 1)
      simp [basePDigitValue]
    have haSucc : a = fun i ↦ b i + 1 := by
      apply basePDigitValue_injective (p := p) (f := f) (by omega) a
        (fun i ↦ b i + 1)
      · intro i
        have := ha i
        omega
      · intro i
        have := hb i
        omega
      · rw [hplusOne]
        change A = B + M
        exact hA
    refine ⟨1, fun i ↦ ?_⟩
    rw [congrFun haSucc i]
    push_cast
    omega
  · rw [hkZero] at hk
    norm_num at hk
    have hAB : A = B := by omega
    have hab : a = b := by
      apply basePDigitValue_injective (p := p) (f := f) (by omega) a b
      · intro i
        have := ha i
        omega
      · intro i
        have := hb i
        omega
      · change A = B
        exact hAB
    refine ⟨0, fun i ↦ ?_⟩
    rw [congrFun hab i]
    omega
  · rw [hkOne] at hk
    norm_num at hk
    have hA : A = 0 := by omega
    have hB : B = M := by omega
    have haZero : a = fun _ ↦ 0 := by
      apply basePDigitValue_injective (p := p) (f := f) (by omega) a (fun _ ↦ 0)
      · intro i
        have := ha i
        omega
      · intro i
        omega
      · simpa [A, basePDigitValue] using hA
    have hbOne : b = fun _ ↦ 1 := by
      apply basePDigitValue_injective (p := p) (f := f) (by omega) b (fun _ ↦ 1)
      · intro i
        have := hb i
        omega
      · intro i
        omega
      · simpa [B, M]
    refine ⟨-1, fun i ↦ ?_⟩
    rw [congrFun haZero i, congrFun hbOne i]
    norm_num

/-- A `p`-bounded natural number that vanishes modulo `p - 1` is either zero
or `p - 1`. -/
theorem bounded_eq_zero_or_p_sub_one_of_modEq_zero
    {p u : Nat} (hp : 3 ≤ p) (hu : u ≤ p)
    (hmod : (u : ZMod (p - 1)) = 0) : u = 0 ∨ u = p - 1 := by
  have hcastInt : ((u : Int) : ZMod (p - 1)) = 0 := by
    exact_mod_cast hmod
  have hdivInt : ((p - 1 : Nat) : Int) ∣ (u : Int) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (u : Int) (p - 1)).mp hcastInt
  have hdiv : p - 1 ∣ u := by exact_mod_cast hdivInt
  rcases hdiv with ⟨k, rfl⟩
  have hk : k ≤ 1 := by
    by_contra hk
    have hk' : 2 ≤ k := by omega
    have hmul : (p - 1) * 2 ≤ (p - 1) * k :=
      Nat.mul_le_mul_left (p - 1) hk'
    omega
  interval_cases k <;> simp

/-- In the first support comparison of the critical-target proof, congruence
after adjoining a singleton forces that singleton outside the normalized
target support. -/
theorem basePDigitSingleton_congruence_not_mem
    {p f : Nat} (hp : 3 ≤ p) (hf : 1 ≤ f) (K : Finset (Fin f))
    (hK : K ≠ Finset.univ) (j : Fin f) (b : Fin f → Nat)
    (hb : ∀ i, b i ≤ 1)
    (hcong : Nat.ModEq (basePDigitValue p f (fun _ ↦ 1))
      (basePDigitValue p f (fun i ↦
        (if i ∈ K then 1 else 0) + if i = j then 1 else 0))
      (basePDigitValue p f b)) :
    j ∉ K := by
  classical
  have ha : ∀ i : Fin f,
      (if i ∈ K then 1 else 0) + (if i = j then 1 else 0) ≤ 2 := by
    intro i
    split_ifs <;> omega
  rcases basePDigitDifference_constant hp hf
      (fun i ↦ (if i ∈ K then 1 else 0) + if i = j then 1 else 0)
      b ha hb hcong with ⟨c, hc⟩
  intro hj
  have hex : ∃ i, i ∉ K := by
    by_contra h
    push_neg at h
    apply hK
    ext i
    simp [h i]
  rcases hex with ⟨i, hi⟩
  have hij : i ≠ j := by
    intro hij
    apply hi
    simpa [hij] using hj
  have hcj := hc j
  have hci := hc i
  have hbj := hb j
  simp [hj] at hcj
  simp [hi, hij] at hci
  omega

/-- A family of singleton digit congruences over a support `S` makes `S`
disjoint from the normalized target support `K`. -/
theorem basePDigitSingleton_congruences_disjoint
    {p f : Nat} (hp : 3 ≤ p) (hf : 1 ≤ f) (K S : Finset (Fin f))
    (hK : K ≠ Finset.univ)
    (hwitness : ∀ j, j ∈ S → ∃ b : Fin f → Nat, (∀ i, b i ≤ 1) ∧
      Nat.ModEq (basePDigitValue p f (fun _ ↦ 1))
        (basePDigitValue p f (fun i ↦
          (if i ∈ K then 1 else 0) + if i = j then 1 else 0))
        (basePDigitValue p f b)) :
    Disjoint K S := by
  rw [Finset.disjoint_left]
  intro j hjK hjS
  rcases hwitness j hjS with ⟨b, hb, hcong⟩
  exact basePDigitSingleton_congruence_not_mem hp hf K hK j b hb hcong hjK

/-- The final digit congruence of the critical-target proof classifies two
disjoint supports: the first is empty, and the second is empty or full. -/
theorem basePDigitDisjoint_congruence_classification
    {p f : Nat} (hp : 3 ≤ p) (hf : 1 ≤ f) (K S : Finset (Fin f))
    (hdisjoint : Disjoint K S) (hK : K ≠ Finset.univ)
    (hcong : Nat.ModEq (basePDigitValue p f (fun _ ↦ 1))
      (basePDigitValue p f (fun i ↦
        2 * (if i ∈ K then 1 else 0) + if i ∈ S then 1 else 0))
      (basePDigitValue p f (fun _ ↦ 0))) :
    K = ∅ ∧ (S = ∅ ∨ S = Finset.univ) := by
  classical
  have ha : ∀ i : Fin f,
      2 * (if i ∈ K then 1 else 0) + (if i ∈ S then 1 else 0) ≤ 2 := by
    intro i
    by_cases hiK : i ∈ K
    · have hiS : i ∉ S := by
        exact fun hiS ↦ Finset.disjoint_left.mp hdisjoint hiK hiS
      simp [hiK, hiS]
    · by_cases hiS : i ∈ S <;> simp [hiK, hiS]
  have hb : ∀ _ : Fin f, 0 ≤ 1 := by omega
  rcases basePDigitDifference_constant hp hf
      (fun i ↦ 2 * (if i ∈ K then 1 else 0) + if i ∈ S then 1 else 0)
      (fun _ ↦ 0) ha hb hcong with ⟨c, hc⟩
  have hex : ∃ i, i ∉ K := by
    by_contra h
    push_neg at h
    apply hK
    ext i
    simp [h i]
  rcases hex with ⟨i, hiK⟩
  have hci := hc i
  by_cases hiS : i ∈ S
  · simp [hiK, hiS] at hci
    have hKempty : K = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hkK
      have hkS : k ∉ S := fun hkS ↦
        Finset.disjoint_left.mp hdisjoint hkK hkS
      have hck := hc k
      simp [hkK, hkS] at hck
      omega
    have hSuniv : S = Finset.univ := by
      ext s
      simp only [Finset.mem_univ, iff_true]
      by_contra hsS
      have hsK : s ∉ K := by simp [hKempty]
      have hcs := hc s
      simp [hsK, hsS] at hcs
      omega
    exact ⟨hKempty, Or.inr hSuniv⟩
  · simp [hiK, hiS] at hci
    have hKempty : K = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hkK
      have hkS : k ∉ S := fun hkS ↦
        Finset.disjoint_left.mp hdisjoint hkK hkS
      have hck := hc k
      simp [hkK, hkS] at hck
      omega
    have hSempty : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s hsS
      have hsK : s ∉ K := by simp [hKempty]
      have hcs := hc s
      simp [hsK, hsS] at hcs
      omega
    exact ⟨hKempty, Or.inl hSempty⟩

/-- Every niveau-one selected exponent of a critical phantom weight vanishes
after reduction modulo `p - 1`. -/
theorem critical_niveauOneProfileSum_mod_p_sub_one
    {p f : Nat} (hf : 2 ≤ f) (t : ZMod (p ^ f - 1))
    (J : Set (ZMod f)) :
    ZMod.castHom (by
      simpa using Nat.sub_dvd_pow_sub_pow p 1 f) (ZMod (p - 1))
        (niveauOneProfileSum hf (PhantomWeight.critical p f t) J) = 0 := by
  letI : NeZero f := ⟨by omega⟩
  classical
  simp only [niveauOneProfileSum, PhantomWeight.critical,
    PhantomWeight.constantWeight]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [map_mul]
  simp

/-- An empty-profile exponent equality with a critical target forces the
source determinant exponent to vanish modulo `p - 1`. -/
theorem criticalTarget_emptyExponent_forces_t_mod_p_sub_one
    {p f : Nat} (hf : 2 ≤ f) (sigma : PhantomWeight p f)
    (K : Set (ZMod f))
    (hExponent : sigma.t = niveauOneProfileSum hf
      (PhantomWeight.critical p f 0) K) :
    ZMod.castHom (by
      simpa using Nat.sub_dvd_pow_sub_pow p 1 f) (ZMod (p - 1)) sigma.t = 0 := by
  rw [hExponent]
  exact critical_niveauOneProfileSum_mod_p_sub_one hf 0 K

/-- Once the source determinant exponent vanishes modulo `p - 1`, a
singleton-profile exponent equality with a critical target forces the selected
source coordinate to vanish modulo `p - 1`. -/
theorem criticalTarget_singletonExponent_forces_u_mod_p_sub_one
    {p f : Nat} (hp : 3 ≤ p) (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (j : ZMod f) (K : Set (ZMod f))
    (ht : ZMod.castHom (by
      simpa using Nat.sub_dvd_pow_sub_pow p 1 f) (ZMod (p - 1)) sigma.t = 0)
    (hExponent : sigma.t + niveauOneProfileSum hf sigma {j} =
      niveauOneProfileSum hf (PhantomWeight.critical p f 0) K) :
    (sigma.u j : ZMod (p - 1)) = 0 := by
  letI : NeZero f := ⟨by omega⟩
  classical
  let phi : ZMod (p ^ f - 1) →+* ZMod (p - 1) :=
    ZMod.castHom (by simpa using Nat.sub_dvd_pow_sub_pow p 1 f) (ZMod (p - 1))
  have hmap := congrArg phi hExponent
  have hcritical := critical_niveauOneProfileSum_mod_p_sub_one hf
    (0 : ZMod (p ^ f - 1)) K
  change phi sigma.t = 0 at ht
  change phi (niveauOneProfileSum hf (PhantomWeight.critical p f 0) K) = 0 at hcritical
  rw [map_add, ht, zero_add, hcritical] at hmap
  have hpCast : (p : ZMod (p - 1)) = 1 := by
    rw [show p = (p - 1) + 1 by omega, Nat.cast_add, ZMod.natCast_self,
      zero_add]
    norm_num
  have hsum : niveauOneProfileSum hf sigma {j} =
      (sigma.u j : ZMod (p ^ f - 1)) *
        niveauOneFundamentalExponent p f hf j := by
    simp only [niveauOneProfileSum, Set.mem_singleton_iff]
    rw [show Finset.univ.filter (fun i : ZMod f ↦ i = j) = {j} by
      ext i
      simp]
    simp
  rw [hsum, map_mul] at hmap
  have hinverse : phi (niveauOneFundamentalExponent p f hf j) = 1 := by
    rw [niveauOneFundamentalExponent, inversePower, map_pow, map_natCast,
      hpCast, one_pow]
  rw [hinverse, mul_one] at hmap
  simpa [phi] using hmap

/-- Niveau-one critical-target exponent witnesses force the manuscript's
divisibility of the determinant exponent and the zero-or-`p - 1` coordinate
dichotomy. -/
theorem criticalTarget_niveauOneExponentWitnesses_force_coordinates
    {p f : Nat} (hp : 3 ≤ p) (hf : 2 ≤ f)
    (sigma : PhantomWeight p f)
    (hempty : ∃ K : Set (ZMod f), sigma.t = niveauOneProfileSum hf
      (PhantomWeight.critical p f 0) K)
    (hsingleton : ∀ j : ZMod f, ∃ K : Set (ZMod f),
      sigma.t + niveauOneProfileSum hf sigma {j} =
        niveauOneProfileSum hf (PhantomWeight.critical p f 0) K) :
    ZMod.castHom (by
      simpa using Nat.sub_dvd_pow_sub_pow p 1 f) (ZMod (p - 1)) sigma.t = 0 ∧
      ∀ j, sigma.u j = 0 ∨ sigma.u j = p - 1 := by
  rcases hempty with ⟨K, hK⟩
  have ht := criticalTarget_emptyExponent_forces_t_mod_p_sub_one hf sigma K hK
  refine ⟨ht, fun j ↦ ?_⟩
  rcases hsingleton j with ⟨Kj, hKj⟩
  exact bounded_eq_zero_or_p_sub_one_of_modEq_zero hp (sigma.u_le j)
    (criticalTarget_singletonExponent_forces_u_mod_p_sub_one hp hf sigma j Kj ht hKj)

/-- Normalized critical-target containment forces the determinant divisibility
and the zero-or-`p - 1` coordinate dichotomy. -/
theorem criticalTarget_subset_forces_coordinate_dichotomy
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 3 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma : PhantomWeight p f)
    (hsubset : semisimpleCharacterSet (by omega) hf chars sigma ⊆
      semisimpleCharacterSet (by omega) hf chars
        (PhantomWeight.critical p f 0)) :
    ZMod.castHom (by
      simpa using Nat.sub_dvd_pow_sub_pow p 1 f) (ZMod (p - 1)) sigma.t = 0 ∧
      ∀ j, sigma.u j = 0 ∨ sigma.u j = p - 1 := by
  rcases criticalTarget_niveauOneExponentWitnesses_of_subset hp hf chars sigma
    hsubset with ⟨hempty, hsingleton⟩
  exact criticalTarget_niveauOneExponentWitnesses_force_coordinates hp hf sigma
    hempty hsingleton

/-- The reversed finite index whose fundamental exponent is the corresponding
nonnegative power of `p`. -/
def reverseIndex {f : Nat} (i : Fin f) : ZMod f :=
  -(i.val : ZMod f)

/-- Reversal identifies the ordinary finite indices with the manuscript's
cyclic indices. -/
def reverseIndexEquiv (f : Nat) (hf : 1 ≤ f) : Fin f ≃ ZMod f := by
  letI : NeZero f := ⟨by omega⟩
  exact (ZMod.finEquiv f).toEquiv.trans (Equiv.neg (ZMod f))

/-- The reversal equivalence has the expected explicit value. -/
theorem reverseIndexEquiv_apply {f : Nat} (hf : 1 ≤ f) (i : Fin f) :
    reverseIndexEquiv f hf i = reverseIndex i := by
  letI : NeZero f := ⟨by omega⟩
  change -((ZMod.finEquiv f) i) = -(i.val : ZMod f)
  congr 1
  cases f with
  | zero => omega
  | succ n =>
      apply ZMod.val_injective
      change i.val = ((i.val : Nat) : ZMod (n + 1)).val
      rw [ZMod.val_natCast_of_lt i.isLt]

/-- At a reversed index, the manuscript's inverse-power convention becomes
the ordinary nonnegative power used in base-`p` expansions. -/
theorem niveauOneFundamentalExponent_reverseIndex {p f : Nat}
    (hp : 3 ≤ p) (hf : 2 ≤ f) (i : Fin f) :
    niveauOneFundamentalExponent p f hf (reverseIndex i) =
      (p : ZMod (p ^ f - 1)) ^ i.val := by
  letI : NeZero f := ⟨by omega⟩
  by_cases hi : i.val = 0
  · have hieq : i = 0 := Fin.ext hi
    subst i
    simp [reverseIndex, niveauOneFundamentalExponent, inversePower]
    rw [← Nat.cast_pow]
    have hq : 1 ≤ p ^ f := one_le_pow₀ (by omega)
    rw [show p ^ f = (p ^ f - 1) + 1 by omega, Nat.cast_add,
      ZMod.natCast_self, zero_add]
    norm_num
  · have hcast : (i.val : ZMod f) ≠ 0 := by
      intro hzero
      have hval := congrArg ZMod.val hzero
      rw [ZMod.val_natCast_of_lt i.isLt] at hval
      simp only [ZMod.val_zero] at hval
      exact hi hval
    have hnegval : (-(i.val : ZMod f)).val = f - i.val := by
      rw [ZMod.neg_val, if_neg hcast, ZMod.val_natCast_of_lt i.isLt]
    rw [niveauOneFundamentalExponent, inversePower, reverseIndex, hnegval]
    congr 1
    omega

/-- The binary base-`p` digit function attached to a niveau-one profile after
reversing the cyclic indices. -/
noncomputable def reverseProfileDigits {f : Nat} (K : Set (ZMod f))
    (i : Fin f) : Nat := by
  classical
  exact if reverseIndex i ∈ K then 1 else 0

/-- A critical niveau-one profile sum is `(p - 1)` times the associated
binary base-`p` value. -/
theorem critical_niveauOneProfileSum_eq_basePDigitValue
    {p f : Nat} (hp : 3 ≤ p) (hf : 2 ≤ f)
    (t : ZMod (p ^ f - 1)) (K : Set (ZMod f)) :
    niveauOneProfileSum hf (PhantomWeight.critical p f t) K =
      (((p - 1) * basePDigitValue p f (reverseProfileDigits K) : Nat) :
        ZMod (p ^ f - 1)) := by
  letI : NeZero f := ⟨by omega⟩
  classical
  have hreindex := Equiv.sum_comp (reverseIndexEquiv f (by omega))
    (fun i : ZMod f ↦ if i ∈ K then
      ((p - 1 : Nat) : ZMod (p ^ f - 1)) *
        niveauOneFundamentalExponent p f hf i else 0)
  rw [niveauOneProfileSum]
  simp only [PhantomWeight.critical, PhantomWeight.constantWeight]
  rw [Finset.sum_filter]
  rw [← hreindex]
  simp only [reverseIndexEquiv_apply]
  rw [basePDigitValue, Nat.cast_mul, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [niveauOneFundamentalExponent_reverseIndex hp hf i]
  by_cases hi : reverseIndex i ∈ K
  · simp [reverseProfileDigits, hi, Nat.cast_sub (by omega : 1 ≤ p)]
  · simp [reverseProfileDigits, hi]

/-- The integral geometric-series identity in the base-digit normalization. -/
theorem basePDigitGeometricSum_int (p f : Nat) :
    ((p : Int) - 1) *
        (basePDigitValue p f (fun _ ↦ 1) : Int) =
      (p : Int) ^ f - 1 := by
  induction f with
  | zero => simp [basePDigitValue]
  | succ n ih =>
      rw [basePDigitValue_succ]
      push_cast
      calc
        ((p : Int) - 1) *
            (1 + (p : Int) * (basePDigitValue p n (fun _ ↦ 1) : Int)) =
          (p : Int) * (((p : Int) - 1) *
            (basePDigitValue p n (fun _ ↦ 1) : Int)) + ((p : Int) - 1) := by ring
        _ = (p : Int) * ((p : Int) ^ n - 1) + ((p : Int) - 1) := by rw [ih]
        _ = (p : Int) ^ (n + 1) - 1 := by rw [pow_succ]; ring

/-- Equality after multiplication by `p - 1` modulo `p^f - 1` cancels to
congruence modulo the geometric sum. -/
theorem basePDigitFactor_cancel {p f A B : Nat} (hp : 3 ≤ p) (_hf : 1 ≤ f)
    (h : (((p - 1) * A : Nat) : ZMod (p ^ f - 1)) =
      (((p - 1) * B : Nat) : ZMod (p ^ f - 1))) :
    Nat.ModEq (basePDigitValue p f (fun _ ↦ 1)) A B := by
  let M := basePDigitValue p f (fun _ ↦ 1)
  have hInt : ((((p : Int) - 1) * (A : Int) : Int) : ZMod (p ^ f - 1)) =
      ((((p : Int) - 1) * (B : Int) : Int) : ZMod (p ^ f - 1)) := by
    push_cast
    norm_num [Nat.cast_sub (by omega : 1 ≤ p)] at h ⊢
    exact h
  have hdvd : ((p ^ f - 1 : Nat) : Int) ∣
      ((p : Int) - 1) * ((B : Int) - (A : Int)) := by
    have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub
      (((p : Int) - 1) * (A : Int))
      (((p : Int) - 1) * (B : Int)) (p ^ f - 1)).mp hInt
    convert hdiv using 1
    ring
  have hpow : ((p ^ f - 1 : Nat) : Int) = ((p : Int) ^ f - 1) := by
    rw [Nat.cast_sub (by exact one_le_pow₀ (by omega : 1 ≤ p)), Nat.cast_pow,
      Nat.cast_one]
  rw [hpow, ← basePDigitGeometricSum_int p f] at hdvd
  rcases hdvd with ⟨c, hc⟩
  have hfactor : (B : Int) - (A : Int) = (M : Int) * c := by
    apply mul_left_cancel₀ (show (p : Int) - 1 ≠ 0 by omega)
    calc
      ((p : Int) - 1) * ((B : Int) - (A : Int)) =
          (((p : Int) - 1) * (M : Int)) * c := hc
      _ = ((p : Int) - 1) * ((M : Int) * c) := by ring
  apply Nat.modEq_iff_dvd.mpr
  change (M : Int) ∣ (B : Int) - (A : Int)
  exact ⟨c, hfactor⟩

/-- The finite support of the reversed binary digits of a profile. -/
noncomputable def reverseProfileSupport {f : Nat}
    (K : Set (ZMod f)) : Finset (Fin f) := by
  classical
  exact Finset.univ.filter fun i ↦ reverseIndex i ∈ K

/-- Membership in the reversed finite support. -/
theorem mem_reverseProfileSupport {f : Nat} (K : Set (ZMod f))
    (i : Fin f) :
    i ∈ reverseProfileSupport K ↔ reverseIndex i ∈ K := by
  classical
  simp [reverseProfileSupport]

/-- Reversed profile digits are the indicator of their finite support. -/
theorem reverseProfileDigits_eq_indicator {f : Nat} (K : Set (ZMod f))
    (i : Fin f) :
    reverseProfileDigits K i =
      if i ∈ reverseProfileSupport K then 1 else 0 := by
  classical
  simp [reverseProfileDigits, reverseProfileSupport]

/-- Normalize the full target support to the empty support, as in the
manuscript. -/
noncomputable def normalizedReverseProfileSupport {f : Nat}
    (K : Set (ZMod f)) : Finset (Fin f) := by
  classical
  exact if reverseProfileSupport K = Finset.univ then ∅
    else reverseProfileSupport K

/-- The normalized target support is not full. -/
theorem normalizedReverseProfileSupport_ne_univ {f : Nat} (hf : 1 ≤ f)
    (K : Set (ZMod f)) :
    normalizedReverseProfileSupport K ≠ Finset.univ := by
  classical
  simp only [normalizedReverseProfileSupport]
  split_ifs with h
  · intro hempty
    let i : Fin f := ⟨0, by omega⟩
    have hi : i ∈ (∅ : Finset (Fin f)) := by rw [hempty]; simp
    simp at hi
  · exact h

/-- The natural-number geometric-series identity used to normalize a full
target support. -/
theorem basePDigitGeometricSum {p f : Nat} (hp : 3 ≤ p) :
    (p - 1) * basePDigitValue p f (fun _ ↦ 1) = p ^ f - 1 := by
  apply Nat.cast_injective (R := Int)
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one,
    Nat.cast_sub (one_le_pow₀ (by omega : 1 ≤ p)), Nat.cast_pow,
    Nat.cast_one]
  exact basePDigitGeometricSum_int p f

/-- Replacing a full target support by the empty support preserves the
critical profile sum modulo `p^f - 1`. -/
theorem normalizedReverseProfileSupport_cast {p f : Nat}
    (hp : 3 ≤ p) (_hf : 1 ≤ f) (K : Set (ZMod f)) :
    (((p - 1) * basePDigitValue p f (reverseProfileDigits K) : Nat) :
        ZMod (p ^ f - 1)) =
      (((p - 1) * basePDigitValue p f (fun i ↦
        if i ∈ normalizedReverseProfileSupport K then 1 else 0) : Nat) :
        ZMod (p ^ f - 1)) := by
  classical
  by_cases hfull : reverseProfileSupport K = Finset.univ
  · have hdigits : reverseProfileDigits K = fun _ ↦ 1 := by
      funext i
      rw [reverseProfileDigits_eq_indicator]
      simp [hfull]
    rw [hdigits]
    simp [normalizedReverseProfileSupport, hfull]
    norm_num [← Nat.cast_mul, basePDigitGeometricSum hp]
    simp [basePDigitValue]
  · simp only [normalizedReverseProfileSupport, if_neg hfull]
    congr 2
    congr 1
    funext i
    exact reverseProfileDigits_eq_indicator K i

/-- The singleton profile sum at a reversed index is the corresponding
single base-`p` place when that coordinate is `p - 1`. -/
theorem niveauOneProfileSum_singleton_reverseIndex
    {p f : Nat} (hp : 3 ≤ p) (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (i : Fin f)
    (hi : sigma.u (reverseIndex i) = p - 1) :
    niveauOneProfileSum hf sigma {reverseIndex i} =
      (((p - 1) * p ^ i.val : Nat) : ZMod (p ^ f - 1)) := by
  letI : NeZero f := ⟨by omega⟩
  classical
  rw [niveauOneProfileSum]
  simp only [Set.mem_singleton_iff]
  rw [show Finset.univ.filter (fun x : ZMod f ↦ x = reverseIndex i) =
      {reverseIndex i} by ext; simp]
  rw [Finset.sum_singleton, hi,
    niveauOneFundamentalExponent_reverseIndex hp hf i,
    Nat.cast_mul, Nat.cast_pow]

/-- The finite support of source coordinates equal to `p - 1`, expressed in
the reversed base-digit indexing. -/
noncomputable def criticalCoordinateSupport {p f : Nat}
    (sigma : PhantomWeight p f) : Finset (Fin f) := by
  classical
  exact Finset.univ.filter fun i ↦ sigma.u (reverseIndex i) = p - 1

/-- Membership in the reversed critical-coordinate support. -/
theorem mem_criticalCoordinateSupport {p f : Nat}
    (sigma : PhantomWeight p f) (i : Fin f) :
    i ∈ criticalCoordinateSupport sigma ↔
      sigma.u (reverseIndex i) = p - 1 := by
  classical
  simp [criticalCoordinateSupport]

/-- Under the zero-or-`p - 1` coordinate dichotomy, the full source profile
sum is `(p - 1)` times the base-`p` value of its support. -/
theorem niveauOneProfileSum_univ_eq_basePDigitValue_of_dichotomy
    {p f : Nat} (hp : 3 ≤ p) (hf : 2 ≤ f)
    (sigma : PhantomWeight p f)
    (hu : ∀ j, sigma.u j = 0 ∨ sigma.u j = p - 1) :
    niveauOneProfileSum hf sigma Set.univ =
      (((p - 1) * basePDigitValue p f (fun i ↦
        if i ∈ criticalCoordinateSupport sigma then 1 else 0) : Nat) :
        ZMod (p ^ f - 1)) := by
  letI : NeZero f := ⟨by omega⟩
  classical
  have hreindex := Equiv.sum_comp (reverseIndexEquiv f (by omega))
    (fun i : ZMod f ↦ (sigma.u i : ZMod (p ^ f - 1)) *
      niveauOneFundamentalExponent p f hf i)
  rw [niveauOneProfileSum]
  simp only [Set.mem_univ, Finset.filter_true]
  rw [← hreindex]
  simp only [reverseIndexEquiv_apply]
  rw [basePDigitValue, Nat.cast_mul, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [niveauOneFundamentalExponent_reverseIndex hp hf i]
  rcases hu (reverseIndex i) with hzero | hsub
  · have hnot : i ∉ criticalCoordinateSupport sigma := by
      rw [mem_criticalCoordinateSupport]
      omega
    simp [hzero, hnot]
  · have hmem : i ∈ criticalCoordinateSupport sigma :=
      (mem_criticalCoordinateSupport sigma i).mpr hsub
    simp [hsub, hmem, Nat.cast_sub (by omega : 1 ≤ p)]

/-- A profile and its complement partition the full niveau-one profile sum. -/
theorem niveauOneProfileSum_add_compl {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (K : Set (ZMod f)) :
    niveauOneProfileSum hf sigma K + niveauOneProfileSum hf sigma Kᶜ =
      niveauOneProfileSum hf sigma Set.univ := by
  letI : NeZero f := ⟨by omega⟩
  classical
  simp only [niveauOneProfileSum]
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  simp only [Set.mem_compl_iff, Set.mem_univ, if_true]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ K <;> simp [hi]

/-- The full niveau-one profile sum of a critical weight vanishes modulo
`p^f - 1`. -/
theorem critical_niveauOneProfileSum_univ_eq_zero {p f : Nat}
    (hp : 3 ≤ p) (hf : 2 ≤ f) (t : ZMod (p ^ f - 1)) :
    niveauOneProfileSum hf (PhantomWeight.critical p f t) Set.univ = 0 := by
  rw [critical_niveauOneProfileSum_eq_basePDigitValue hp hf t Set.univ]
  have hdigits : reverseProfileDigits (Set.univ : Set (ZMod f)) = fun _ ↦ 1 := by
    funext i
    simp [reverseProfileDigits]
  rw [hdigits, basePDigitGeometricSum hp]
  exact ZMod.natCast_self (p ^ f - 1)

/-- Complementary critical profile sums add to zero. -/
theorem critical_niveauOneProfileSum_add_compl_eq_zero
    {p f : Nat} (hp : 3 ≤ p) (hf : 2 ≤ f)
    (t : ZMod (p ^ f - 1)) (K : Set (ZMod f)) :
    niveauOneProfileSum hf (PhantomWeight.critical p f t) K +
        niveauOneProfileSum hf (PhantomWeight.critical p f t) Kᶜ = 0 := by
  rw [niveauOneProfileSum_add_compl hf (PhantomWeight.critical p f t) K,
    critical_niveauOneProfileSum_univ_eq_zero hp hf t]

/-- Adjoining a singleton base digit adds its single place value. -/
theorem basePDigitValue_add_singleton {p f : Nat}
    (K : Finset (Fin f)) (j : Fin f) :
    basePDigitValue p f (fun i ↦
        (if i ∈ K then 1 else 0) + if i = j then 1 else 0) =
      basePDigitValue p f (fun i ↦ if i ∈ K then 1 else 0) + p ^ j.val := by
  classical
  simp [basePDigitValue, Nat.add_mul, Finset.sum_add_distrib]

/-- The combined digit value of two support indicators is the corresponding
linear combination of their values. -/
theorem basePDigitValue_two_supports {p f : Nat}
    (K S : Finset (Fin f)) :
    basePDigitValue p f (fun i ↦
        2 * (if i ∈ K then 1 else 0) + if i ∈ S then 1 else 0) =
      2 * basePDigitValue p f (fun i ↦ if i ∈ K then 1 else 0) +
        basePDigitValue p f (fun i ↦ if i ∈ S then 1 else 0) := by
  classical
  simp [basePDigitValue, Nat.add_mul, Finset.sum_add_distrib,
    Finset.mul_sum]

/-- The normalized empty, complementary, and singleton exponent witnesses
classify the source as unramified or critical. -/
theorem criticalTarget_exponentWitnesses_classification
    {p f : Nat} (hp : 3 ≤ p) (hf : 2 ≤ f)
    (sigma : PhantomWeight p f)
    (hpair : ∃ K : Set (ZMod f),
      sigma.t = niveauOneProfileSum hf (PhantomWeight.critical p f 0) K ∧
      sigma.t + niveauOneProfileSum hf sigma Set.univ =
        niveauOneProfileSum hf (PhantomWeight.critical p f 0) Kᶜ)
    (hsingleton : ∀ j : ZMod f, ∃ K : Set (ZMod f),
      sigma.t + niveauOneProfileSum hf sigma {j} =
        niveauOneProfileSum hf (PhantomWeight.critical p f 0) K)
    (hu : ∀ j, sigma.u j = 0 ∨ sigma.u j = p - 1) :
    sigma = PhantomWeight.unramified p f 0 ∨
      sigma = PhantomWeight.critical p f 0 := by
  classical
  rcases hpair with ⟨K, hleft, hright⟩
  let K0 := normalizedReverseProfileSupport K
  let S := criticalCoordinateSupport sigma
  have hK0 : K0 ≠ Finset.univ := by
    exact normalizedReverseProfileSupport_ne_univ (by omega) K
  have hdet : sigma.t =
      (((p - 1) * basePDigitValue p f (fun i ↦
        if i ∈ K0 then 1 else 0) : Nat) : ZMod (p ^ f - 1)) := by
    calc
      sigma.t = niveauOneProfileSum hf (PhantomWeight.critical p f 0) K := hleft
      _ = (((p - 1) * basePDigitValue p f (reverseProfileDigits K) : Nat) :
          ZMod (p ^ f - 1)) :=
        critical_niveauOneProfileSum_eq_basePDigitValue hp hf 0 K
      _ = (((p - 1) * basePDigitValue p f (fun i ↦
          if i ∈ K0 then 1 else 0) : Nat) : ZMod (p ^ f - 1)) :=
        normalizedReverseProfileSupport_cast hp (by omega) K
  have hwitness : ∀ j, j ∈ S → ∃ b : Fin f → Nat, (∀ i, b i ≤ 1) ∧
      Nat.ModEq (basePDigitValue p f (fun _ ↦ 1))
        (basePDigitValue p f (fun i ↦
          (if i ∈ K0 then 1 else 0) + if i = j then 1 else 0))
        (basePDigitValue p f b) := by
    intro j hj
    have hcoord : sigma.u (reverseIndex j) = p - 1 := by
      exact (mem_criticalCoordinateSupport sigma j).mp hj
    rcases hsingleton (reverseIndex j) with ⟨Kj, hKj⟩
    refine ⟨reverseProfileDigits Kj, ?_, ?_⟩
    · intro i
      by_cases hi : reverseIndex i ∈ Kj <;> simp [reverseProfileDigits, hi]
    · have hcast :
          (((p - 1) *
              (basePDigitValue p f (fun i ↦ if i ∈ K0 then 1 else 0) +
                p ^ j.val) : Nat) : ZMod (p ^ f - 1)) =
            (((p - 1) * basePDigitValue p f (reverseProfileDigits Kj) : Nat) :
              ZMod (p ^ f - 1)) := by
        calc
          (((p - 1) *
              (basePDigitValue p f (fun i ↦ if i ∈ K0 then 1 else 0) +
                p ^ j.val) : Nat) : ZMod (p ^ f - 1)) =
              (((p - 1) * basePDigitValue p f
                    (fun i ↦ if i ∈ K0 then 1 else 0) : Nat) :
                  ZMod (p ^ f - 1)) +
                (((p - 1) * p ^ j.val : Nat) : ZMod (p ^ f - 1)) := by
                    push_cast
                    ring
          _ = sigma.t + niveauOneProfileSum hf sigma {reverseIndex j} := by
            rw [hdet, niveauOneProfileSum_singleton_reverseIndex hp hf sigma j hcoord]
          _ = niveauOneProfileSum hf (PhantomWeight.critical p f 0) Kj := hKj
          _ = (((p - 1) * basePDigitValue p f
                (reverseProfileDigits Kj) : Nat) : ZMod (p ^ f - 1)) :=
            critical_niveauOneProfileSum_eq_basePDigitValue hp hf 0 Kj
      rw [basePDigitValue_add_singleton]
      exact basePDigitFactor_cancel hp (by omega) hcast
  have hdisjoint : Disjoint K0 S :=
    basePDigitSingleton_congruences_disjoint hp (by omega) K0 S hK0 hwitness
  have hfull : niveauOneProfileSum hf sigma Set.univ =
      (((p - 1) * basePDigitValue p f (fun i ↦
        if i ∈ S then 1 else 0) : Nat) : ZMod (p ^ f - 1)) :=
    niveauOneProfileSum_univ_eq_basePDigitValue_of_dichotomy hp hf sigma hu
  have hsumzero : 2 * sigma.t + niveauOneProfileSum hf sigma Set.univ = 0 := by
    calc
      2 * sigma.t + niveauOneProfileSum hf sigma Set.univ =
          sigma.t + (sigma.t + niveauOneProfileSum hf sigma Set.univ) := by ring
      _ = niveauOneProfileSum hf (PhantomWeight.critical p f 0) K +
          niveauOneProfileSum hf (PhantomWeight.critical p f 0) Kᶜ := by
        rw [hright, hleft]
      _ = 0 := critical_niveauOneProfileSum_add_compl_eq_zero hp hf 0 K
  have hcastFinal :
      (((p - 1) *
        (2 * basePDigitValue p f (fun i ↦ if i ∈ K0 then 1 else 0) +
          basePDigitValue p f (fun i ↦ if i ∈ S then 1 else 0)) : Nat) :
          ZMod (p ^ f - 1)) =
        (((p - 1) * 0 : Nat) : ZMod (p ^ f - 1)) := by
    calc
      (((p - 1) *
        (2 * basePDigitValue p f (fun i ↦ if i ∈ K0 then 1 else 0) +
          basePDigitValue p f (fun i ↦ if i ∈ S then 1 else 0)) : Nat) :
          ZMod (p ^ f - 1)) =
        2 * (((p - 1) * basePDigitValue p f
          (fun i ↦ if i ∈ K0 then 1 else 0) : Nat) : ZMod (p ^ f - 1)) +
          (((p - 1) * basePDigitValue p f
            (fun i ↦ if i ∈ S then 1 else 0) : Nat) : ZMod (p ^ f - 1)) := by
          push_cast
          ring
      _ = 2 * sigma.t + niveauOneProfileSum hf sigma Set.univ := by
        rw [hdet, hfull]
      _ = 0 := hsumzero
      _ = (((p - 1) * 0 : Nat) : ZMod (p ^ f - 1)) := by simp
  have hcong : Nat.ModEq (basePDigitValue p f (fun _ ↦ 1))
      (basePDigitValue p f (fun i ↦
        2 * (if i ∈ K0 then 1 else 0) + if i ∈ S then 1 else 0))
      (basePDigitValue p f (fun _ ↦ 0)) := by
    rw [basePDigitValue_two_supports]
    simpa [basePDigitValue] using
      basePDigitFactor_cancel hp (by omega) hcastFinal
  rcases basePDigitDisjoint_congruence_classification hp (by omega) K0 S
      hdisjoint hK0 hcong with ⟨hKempty, hSempty | hSfull⟩
  · left
    apply PhantomWeight.ext
    · funext j
      rcases hu j with hj | hj
      · simpa [PhantomWeight.unramified, PhantomWeight.constantWeight] using hj
      · let i := (reverseIndexEquiv f (by omega)).symm j
        have hindex : reverseIndex i = j := by
          rw [← reverseIndexEquiv_apply (by omega)]
          exact Equiv.apply_symm_apply (reverseIndexEquiv f (by omega)) j
        have hi : i ∈ S := by
          rw [mem_criticalCoordinateSupport, hindex]
          exact hj
        rw [hSempty] at hi
        simp at hi
    · have ht : sigma.t = 0 := by
        simpa [hKempty, basePDigitValue] using hdet
      simpa [PhantomWeight.unramified, PhantomWeight.constantWeight] using ht
  · right
    apply PhantomWeight.ext
    · funext j
      let i := (reverseIndexEquiv f (by omega)).symm j
      have hindex : reverseIndex i = j := by
        rw [← reverseIndexEquiv_apply (by omega)]
        exact Equiv.apply_symm_apply (reverseIndexEquiv f (by omega)) j
      have hi : i ∈ S := by simp [hSfull]
      have hcoord := (mem_criticalCoordinateSupport sigma i).mp hi
      simpa [hindex, PhantomWeight.critical, PhantomWeight.constantWeight] using hcoord
    · have ht : sigma.t = 0 := by
        simpa [hKempty, basePDigitValue] using hdet
      simpa [PhantomWeight.critical, PhantomWeight.constantWeight] using ht

/-- Raw containment in a critical target supplies the empty, complementary,
and singleton exponent witnesses after subtracting the target twist. -/
theorem criticalTarget_relativeExponentWitnesses_of_subset
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 3 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma : PhantomWeight p f) (t : ZMod (p ^ f - 1))
    (hsubset : semisimpleCharacterSet (by omega) hf chars sigma ⊆
      semisimpleCharacterSet (by omega) hf chars
        (PhantomWeight.critical p f t)) :
    (∃ K : Set (ZMod f),
      sigma.t - t = niveauOneProfileSum hf (PhantomWeight.critical p f 0) K ∧
      (sigma.t - t) + niveauOneProfileSum hf sigma Set.univ =
        niveauOneProfileSum hf (PhantomWeight.critical p f 0) Kᶜ) ∧
    (∀ j : ZMod f, ∃ K : Set (ZMod f),
      (sigma.t - t) + niveauOneProfileSum hf sigma {j} =
        niveauOneProfileSum hf (PhantomWeight.critical p f 0) K) := by
  constructor
  · rcases criticalTarget_niveauOneProfileWitness_of_subset hp hf chars
        sigma t hsubset ∅ with ⟨K, hpair⟩
    have hexp := niveauOneProfileCharacterExponents_eq_of_pair_eq
      (by omega) hf chars sigma (PhantomWeight.critical p f t) ∅ K hpair
    change OrderedCharacterExponents.niveauOne
        (sigma.t + niveauOneProfileSum hf sigma ∅)
        (sigma.t + niveauOneProfileSum hf sigma ∅ᶜ) =
      OrderedCharacterExponents.niveauOne
        (t + niveauOneProfileSum hf (PhantomWeight.critical p f t) K)
        (t + niveauOneProfileSum hf (PhantomWeight.critical p f t) Kᶜ) at hexp
    injection hexp with hleft hright
    refine ⟨K, ?_, ?_⟩
    · calc
        sigma.t - t =
            (sigma.t + niveauOneProfileSum hf sigma ∅) - t := by
              simp [niveauOneProfileSum]
        _ = (t + niveauOneProfileSum hf (PhantomWeight.critical p f t) K) - t := by
          rw [hleft]
        _ = niveauOneProfileSum hf (PhantomWeight.critical p f 0) K := by
          change (t + niveauOneProfileSum hf (PhantomWeight.critical p f 0) K) - t = _
          ring
    · calc
        (sigma.t - t) + niveauOneProfileSum hf sigma Set.univ =
            (sigma.t + niveauOneProfileSum hf sigma Set.univ) - t := by ring
        _ = (t + niveauOneProfileSum hf (PhantomWeight.critical p f t) Kᶜ) - t := by
          simpa using congrArg (fun x ↦ x - t) hright
        _ = niveauOneProfileSum hf (PhantomWeight.critical p f 0) Kᶜ := by
          change (t + niveauOneProfileSum hf (PhantomWeight.critical p f 0) Kᶜ) - t = _
          ring
  · intro j
    rcases criticalTarget_niveauOneProfileWitness_of_subset hp hf chars
        sigma t hsubset {j} with ⟨K, hpair⟩
    have hexp := niveauOneProfileCharacterExponents_eq_of_pair_eq
      (by omega) hf chars sigma (PhantomWeight.critical p f t) {j} K hpair
    change OrderedCharacterExponents.niveauOne
        (sigma.t + niveauOneProfileSum hf sigma {j})
        (sigma.t + niveauOneProfileSum hf sigma {j}ᶜ) =
      OrderedCharacterExponents.niveauOne
        (t + niveauOneProfileSum hf (PhantomWeight.critical p f t) K)
        (t + niveauOneProfileSum hf (PhantomWeight.critical p f t) Kᶜ) at hexp
    injection hexp with hleft _
    refine ⟨K, ?_⟩
    calc
      (sigma.t - t) + niveauOneProfileSum hf sigma {j} =
          (sigma.t + niveauOneProfileSum hf sigma {j}) - t := by ring
      _ = (t + niveauOneProfileSum hf (PhantomWeight.critical p f t) K) - t := by
        rw [hleft]
      _ = niveauOneProfileSum hf (PhantomWeight.critical p f 0) K := by
        change (t + niveauOneProfileSum hf (PhantomWeight.critical p f 0) K) - t = _
        ring

/-- A phantom weight whose semisimple character set lies in that of a
critical target is exactly the unramified or critical weight with the same
determinant twist. -/
-- KLSposet.criticalTarget_subset_classification formalizes \label{prop:critical-target} in poset.tex.
theorem criticalTarget_subset_classification
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 3 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma : PhantomWeight p f) (t : ZMod (p ^ f - 1))
    (hsubset : semisimpleCharacterSet (by omega) hf chars sigma ⊆
      semisimpleCharacterSet (by omega) hf chars
        (PhantomWeight.critical p f t)) :
    sigma = PhantomWeight.unramified p f t ∨
      sigma = PhantomWeight.critical p f t := by
  let tau : PhantomWeight p f :=
    { u := sigma.u
      u_le := sigma.u_le
      t := sigma.t - t }
  rcases criticalTarget_relativeExponentWitnesses_of_subset hp hf chars sigma t
      hsubset with ⟨hpair, hsingleton⟩
  have hpairTau : ∃ K : Set (ZMod f),
      tau.t = niveauOneProfileSum hf (PhantomWeight.critical p f 0) K ∧
      tau.t + niveauOneProfileSum hf tau Set.univ =
        niveauOneProfileSum hf (PhantomWeight.critical p f 0) Kᶜ := by
    simpa only [tau, niveauOneProfileSum] using hpair
  have hsingletonTau : ∀ j : ZMod f, ∃ K : Set (ZMod f),
      tau.t + niveauOneProfileSum hf tau {j} =
        niveauOneProfileSum hf (PhantomWeight.critical p f 0) K := by
    simpa only [tau, niveauOneProfileSum] using hsingleton
  have hu : ∀ j, tau.u j = 0 ∨ tau.u j = p - 1 :=
    (criticalTarget_niveauOneExponentWitnesses_force_coordinates hp hf tau
      ⟨hpairTau.choose, hpairTau.choose_spec.1⟩ hsingletonTau).2
  rcases criticalTarget_exponentWitnesses_classification hp hf tau hpairTau
      hsingletonTau hu with htau | htau
  · left
    apply PhantomWeight.ext
    · have h := congrArg PhantomWeight.u htau
      simpa [tau, PhantomWeight.unramified, PhantomWeight.constantWeight] using h
    · have h := congrArg PhantomWeight.t htau
      simp only [tau, PhantomWeight.unramified, PhantomWeight.constantWeight] at h
      exact sub_eq_zero.mp h
  · right
    apply PhantomWeight.ext
    · have h := congrArg PhantomWeight.u htau
      simpa [tau, PhantomWeight.critical, PhantomWeight.constantWeight] using h
    · have h := congrArg PhantomWeight.t htau
      simp only [tau, PhantomWeight.critical, PhantomWeight.constantWeight] at h
      exact sub_eq_zero.mp h

/-- Every profile of an unramified phantom weight gives a scalar ordered
character pair. -/
theorem unramified_profileCharacterPair_isScalar
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 3 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (t : ZMod (p ^ f - 1)) (P : Profile f) :
    (profileCharacterPair (by omega) hf chars
      (PhantomWeight.unramified p f t) P).IsScalar := by
  cases P with
  | niveauOne J =>
      simp [OrderedCharacterPair.IsScalar, profileCharacterPair,
        niveauOneCharacterProduct, PhantomWeight.unramified,
        PhantomWeight.constantWeight]
  | niveauTwo J hJ =>
      simp [OrderedCharacterPair.IsScalar, profileCharacterPair,
        niveauTwoCharacterProduct, PhantomWeight.periodicU,
        PhantomWeight.unramified, PhantomWeight.constantWeight]

/-- Every profile pair of the unramified weight is the empty niveau-one
profile pair of the critical weight with the same determinant twist. -/
theorem unramified_profileCharacterPair_eq_critical_empty
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 3 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (t : ZMod (p ^ f - 1)) (P : Profile f) :
    profileCharacterPair (by omega) hf chars
        (PhantomWeight.unramified p f t) P =
      profileCharacterPair (by omega) hf chars
        (PhantomWeight.critical p f t) (.niveauOne ∅) := by
  have hcriticalEmpty : niveauOneProfileSum hf
      (PhantomWeight.critical p f t) (∅ : Set (ZMod f)) = 0 := by
    simp [niveauOneProfileSum]
  have hcriticalFull : niveauOneProfileSum hf
      (PhantomWeight.critical p f t) (Set.univ : Set (ZMod f)) = 0 :=
    critical_niveauOneProfileSum_univ_eq_zero hp hf t
  rw [profileCharacterPair_eq_realize_exponents,
    profileCharacterPair_eq_realize_exponents]
  cases P with
  | niveauOne J =>
      have hsource : niveauOneProfileSum hf
          (PhantomWeight.unramified p f t) J = 0 := by
        simp [niveauOneProfileSum, PhantomWeight.unramified,
          PhantomWeight.constantWeight]
      have hsourceCompl : niveauOneProfileSum hf
          (PhantomWeight.unramified p f t) Jᶜ = 0 := by
        simp [niveauOneProfileSum, PhantomWeight.unramified,
          PhantomWeight.constantWeight]
      simp only [profileCharacterExponents, realizeOrderedCharacterExponents,
        Set.compl_empty]
      rw [hsource, hsourceCompl, hcriticalEmpty, hcriticalFull]
      rfl
  | niveauTwo J hJ =>
      have hsource : niveauTwoProfileSum hf
          (PhantomWeight.unramified p f t) J = 0 := by
        simp [niveauTwoProfileSum, PhantomWeight.periodicU,
          PhantomWeight.unramified, PhantomWeight.constantWeight]
      have hsourceCompl : niveauTwoProfileSum hf
          (PhantomWeight.unramified p f t) Jᶜ = 0 := by
        simp [niveauTwoProfileSum, PhantomWeight.periodicU,
          PhantomWeight.unramified, PhantomWeight.constantWeight]
      simp only [profileCharacterExponents, realizeOrderedCharacterExponents,
        Set.compl_empty]
      rw [hsource, hsourceCompl, hcriticalEmpty]
      simp only [add_zero, OrderedCharacterPair.mk.injEq]
      constructor
      · exact (niveauOneExponentCharacter_eq_niveauTwo_liftQPlusOne
          (by omega) hf chars t).symm
      · rw [hcriticalFull, add_zero]
        exact (niveauOneExponentCharacter_eq_niveauTwo_liftQPlusOne
          (by omega) hf chars t).symm

/-- The semisimple support set of the unramified weight is contained in that
of the critical weight with the same determinant twist. -/
theorem unramified_semisimpleCharacterSet_subset_critical
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 3 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (t : ZMod (p ^ f - 1)) :
    semisimpleCharacterSet (by omega) hf chars
        (PhantomWeight.unramified p f t) ⊆
      semisimpleCharacterSet (by omega) hf chars
        (PhantomWeight.critical p f t) := by
  rintro rho ⟨P, rfl⟩
  exact ⟨.niveauOne ∅,
    (unramified_profileCharacterPair_eq_critical_empty hp hf chars t P).symm⟩

/-- The unramified-to-critical semisimple support inclusion is strict. -/
theorem unramified_semisimpleCharacterSet_ssubset_critical
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 3 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (t : ZMod (p ^ f - 1)) :
    semisimpleCharacterSet (by omega) hf chars
        (PhantomWeight.unramified p f t) ⊂
      semisimpleCharacterSet (by omega) hf chars
        (PhantomWeight.critical p f t) := by
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨unramified_semisimpleCharacterSet_subset_critical hp hf chars t, ?_⟩
  let K : Set (ZMod (2 * f)) := shiftedNiveauTwoSet hf ∅ 0
  let hK : ∀ i, i ∈ K ↔ i + f ∉ K :=
    shiftedNiveauTwoSet_complementary hf ∅ 0
  let rho := profileCharacterPair (by omega) hf chars
    (PhantomWeight.critical p f t) (.niveauTwo K hK)
  have hcritical : rho ∈ semisimpleCharacterSet (by omega) hf chars
      (PhantomWeight.critical p f t) := ⟨.niveauTwo K hK, rfl⟩
  have hunramified : rho ∉ semisimpleCharacterSet (by omega) hf chars
      (PhantomWeight.unramified p f t) := by
    rintro ⟨P, hP⟩
    have hscalar : rho.IsScalar := by
      rw [← hP]
      exact unramified_profileCharacterPair_isScalar hp hf chars t P
    exact critical_niveauTwoProfileCharacterPair_not_scalar hp hf chars t K hK hscalar
  intro heq
  apply hunramified
  rw [heq]
  exact hcritical

/-- The unramified-to-critical semisimple support inclusion is simple in the
family of support sets of phantom weights. -/
-- KLSposet.unramified_critical_semisimpleCharacterSet_simple formalizes \label{thm:Zss-in-phantom} in poset.tex.
theorem unramified_critical_semisimpleCharacterSet_simple
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 3 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (t : ZMod (p ^ f - 1)) :
    SimpleInclusionIn
      (Set.range fun sigma : PhantomWeight p f ↦
        semisimpleCharacterSet (by omega) hf chars sigma)
      (semisimpleCharacterSet (by omega) hf chars
        (PhantomWeight.unramified p f t))
      (semisimpleCharacterSet (by omega) hf chars
        (PhantomWeight.critical p f t)) := by
  refine ⟨unramified_semisimpleCharacterSet_ssubset_critical hp hf chars t, ?_⟩
  rintro Z ⟨sigma, rfl⟩ ⟨hlower, hupper⟩
  have hsubset := (Set.ssubset_iff_subset_ne.mp hupper).1
  rcases criticalTarget_subset_classification hp hf chars sigma t hsubset with
    hsigma | hsigma
  · subst sigma
    exact (Set.ssubset_iff_subset_ne.mp hlower).2 rfl
  · subst sigma
    exact (Set.ssubset_iff_subset_ne.mp hupper).2 rfl

end KLSposet
