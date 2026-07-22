import KLSposet.Carry

set_option autoImplicit false

namespace KLSposet

/-- A profile is compatible with a pair of phantom weights when the second
weight has an equal character-pair witness at the same niveau. -/
def ProfileCompatible {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 2 ≤ p) (hf : 2 ≤ f) (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f) (J : Profile f) : Prop :=
  ∃ K : Profile f,
    J.niveau = K.niveau ∧
      profileCharacterPair hp hf chars sigma J =
        profileCharacterPair hp hf chars sigma' K

/-- The manuscript's set `P(sigma, sigma')` of compatible profiles. -/
def compatibleProfiles {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 2 ≤ p) (hf : 2 ≤ f) (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f) : Set (Profile f) :=
  {J | ProfileCompatible hp hf chars sigma sigma' J}

theorem mem_compatibleProfiles_iff {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f) (J : Profile f) :
    J ∈ compatibleProfiles hp hf chars sigma sigma' ↔
      ∃ K : Profile f,
        J.niveau = K.niveau ∧
          profileCharacterPair hp hf chars sigma J =
            profileCharacterPair hp hf chars sigma' K :=
  Iff.rfl

/-- A pinning chooses a same-niveau target witness for every compatible
profile. -/
structure Pinning {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 2 ≤ p) (hf : 2 ≤ f) (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f) where
  target : ∀ J, J ∈ compatibleProfiles hp hf chars sigma sigma' → Profile f
  target_niveau : ∀ J hJ, J.niveau = (target J hJ).niveau
  target_pair_eq : ∀ J hJ,
    profileCharacterPair hp hf chars sigma J =
      profileCharacterPair hp hf chars sigma' (target J hJ)

/-- Choice supplies a pinning for every pair of phantom weights. -/
noncomputable def canonicalPinning {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f) : Pinning hp hf chars sigma sigma' where
  target _J hJ := Classical.choose hJ
  target_niveau _J hJ := (Classical.choose_spec hJ).1
  target_pair_eq _J hJ := (Classical.choose_spec hJ).2

/-- The signed input to the carry equation for a same-niveau pair of
profiles, expressed uniformly over the profile-dependent index type. -/
noncomputable def profileCarryInput {p f : Nat} (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight p f) :
    (J K : Profile f) → J.niveau = K.niveau → J.Index → Int
  | .niveauOne J, .niveauOne K, _, i =>
      niveauOneCarryInput sigma sigma' J K i
  | .niveauTwo J hJ, .niveauTwo K hK, _, i =>
      niveauTwoCarryInput hf sigma sigma' J K hJ hK i
  | .niveauOne _, .niveauTwo _ _, h, _ => by cases h
  | .niveauTwo _ _, .niveauOne _, h, _ => by cases h

/-- The carry equation for a same-niveau pair, packaged over the source
profile's niveau-dependent index type. -/
noncomputable def ProfileCarryEquation {p f : Nat} (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight p f) :
    (J K : Profile f) → J.niveau = K.niveau → (J.Index → Int) → Prop
  | .niveauOne J, .niveauOne K, _, x =>
      CarryEquation p (niveauOneCarryInput sigma sigma' J K) x
  | .niveauTwo J hJ, .niveauTwo K hK, _, x =>
      CarryEquation p (niveauTwoCarryInput hf sigma sigma' J K hJ hK) x
  | .niveauOne _, .niveauTwo _ _, h, _ => by cases h
  | .niveauTwo _ _, .niveauOne _, h, _ => by cases h

/-- Equal character pairs at the same niveau determine a unique carry on the
index type of the source profile. -/
theorem profileCarryEquation_existsUnique_of_pair_eq {p f : Nat}
    {I A : Type*} [Monoid I] [CommGroup A] (hp : 2 ≤ p) (hf : 2 ≤ f)
    (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f) (J K : Profile f)
    (hNiveau : J.niveau = K.niveau)
    (hPair : profileCharacterPair hp hf chars sigma J =
      profileCharacterPair hp hf chars sigma' K) :
    ∃! x : J.Index → Int,
      ProfileCarryEquation hf sigma sigma' J K hNiveau x := by
  cases J with
  | niveauOne J =>
      cases K with
      | niveauOne K =>
          simpa only [ProfileCarryEquation, Profile.Index] using
            niveauOneCarryEquation_existsUnique_of_pair_eq hp hf chars
              sigma sigma' J K hPair
      | niveauTwo K hK =>
          simp [Profile.niveau] at hNiveau
  | niveauTwo J hJ =>
      cases K with
      | niveauOne K =>
          simp [Profile.niveau] at hNiveau
      | niveauTwo K hK =>
          simpa only [ProfileCarryEquation, Profile.Index] using
            niveauTwoCarryEquation_existsUnique_of_pair_eq hp hf chars
              sigma sigma' J K hJ hK hPair

/-- Under containment in a noncritical target, every source profile has an
equal target witness at the same niveau. -/
-- KLSposet.mem_compatibleProfiles_of_subset_of_ne_critical formalizes \label{cor:contain-profiles} in poset.tex.
theorem mem_compatibleProfiles_of_subset_of_ne_critical
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 3 ≤ p) (hf : 2 ≤ f) (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f)
    (hsubset : semisimpleCharacterSet (by omega) hf chars sigma ⊆
      semisimpleCharacterSet (by omega) hf chars sigma')
    (hnoncritical : sigma' ≠ PhantomWeight.critical p f sigma'.t)
    (J : Profile f) :
    J ∈ compatibleProfiles (by omega) hf chars sigma sigma' := by
  have hsource : profileCharacterPair (by omega) hf chars sigma J ∈
      semisimpleCharacterSet (by omega) hf chars sigma := ⟨J, rfl⟩
  rcases hsubset hsource with ⟨K, hpair⟩
  cases J with
  | niveauOne J =>
      cases K with
      | niveauOne K =>
          rw [mem_compatibleProfiles_iff]
          exact ⟨.niveauOne K, rfl, hpair.symm⟩
      | niveauTwo K hK =>
          have hscalars := crossNiveauProfileCharacterPair_eq_implies_scalar
            (by omega) hf chars sigma sigma' J K hK hpair.symm
          rcases scalar_niveauOneProfileCharacterPair_eq_niveauTwo hp hf chars
            sigma' K hK hscalars.2 with ⟨L, hconvert⟩
          rw [mem_compatibleProfiles_iff]
          refine ⟨.niveauOne L, rfl, ?_⟩
          exact hpair.symm.trans hconvert.symm
  | niveauTwo J hJ =>
      cases K with
      | niveauOne K =>
          have hscalars := crossNiveauProfileCharacterPair_eq_implies_scalar
            (by omega) hf chars sigma' sigma K J hJ hpair
          rcases noncritical_niveauTwoProfileCharacterPair_eq_niveauOne hp hf
            chars sigma' K hscalars.1 hnoncritical with ⟨L, hL, hconvert⟩
          rw [mem_compatibleProfiles_iff]
          refine ⟨.niveauTwo L hL, rfl, ?_⟩
          exact hpair.symm.trans hconvert.symm
      | niveauTwo K hK =>
          rw [mem_compatibleProfiles_iff]
          exact ⟨.niveauTwo K hK, rfl, hpair.symm⟩

/-- Under containment in a critical target, a profile is compatible exactly
when it is not a scalar niveau-two profile. -/
-- KLSposet.compatibleProfiles_iff_of_subset_of_eq_critical formalizes \label{cor:contain-profiles} in poset.tex.
theorem compatibleProfiles_iff_of_subset_of_eq_critical
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 3 ≤ p) (hf : 2 ≤ f) (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f)
    (hsubset : semisimpleCharacterSet (by omega) hf chars sigma ⊆
      semisimpleCharacterSet (by omega) hf chars sigma')
    (hcritical : sigma' = PhantomWeight.critical p f sigma'.t)
    (J : Profile f) :
    J ∈ compatibleProfiles (by omega) hf chars sigma sigma' ↔
      ¬ (J.niveau = .two ∧
        (profileCharacterPair (by omega) hf chars sigma J).IsScalar) := by
  cases J with
  | niveauOne J =>
      constructor
      · intro _ hbad
        simp [Profile.niveau] at hbad
      · intro _
        have hsubsetCritical : semisimpleCharacterSet (by omega) hf chars sigma ⊆
            semisimpleCharacterSet (by omega) hf chars
              (PhantomWeight.critical p f sigma'.t) := by
          simpa only [← hcritical] using hsubset
        rcases criticalTarget_niveauOneProfileWitness_of_subset hp hf chars
          sigma sigma'.t hsubsetCritical J with ⟨K, hpair⟩
        rw [mem_compatibleProfiles_iff]
        refine ⟨.niveauOne K, rfl, ?_⟩
        rw [hcritical]
        exact hpair
  | niveauTwo J hJ =>
      constructor
      · intro hcompat hbad
        have hscalar :
            (profileCharacterPair (by omega) hf chars sigma
              (.niveauTwo J hJ)).IsScalar := hbad.2
        rcases (mem_compatibleProfiles_iff (by omega) hf chars sigma sigma'
          (.niveauTwo J hJ)).mp hcompat with ⟨K, hNiveau, hpair⟩
        cases K with
        | niveauOne K => simp [Profile.niveau] at hNiveau
        | niveauTwo K hK =>
            have htargetScalar :
                (profileCharacterPair (by omega) hf chars sigma'
                  (.niveauTwo K hK)).IsScalar := by
              simpa only [← hpair] using hscalar
            rw [hcritical] at htargetScalar
            exact critical_niveauTwoProfileCharacterPair_not_scalar hp hf chars
              sigma'.t K hK htargetScalar
      · intro hnot
        have hnonscalar :
            ¬ (profileCharacterPair (by omega) hf chars sigma
              (.niveauTwo J hJ)).IsScalar := by
          intro hscalar
          exact hnot ⟨rfl, hscalar⟩
        have hsource :
            profileCharacterPair (by omega) hf chars sigma (.niveauTwo J hJ) ∈
              semisimpleCharacterSet (by omega) hf chars sigma :=
          ⟨.niveauTwo J hJ, rfl⟩
        rcases hsubset hsource with ⟨K, hpair⟩
        cases K with
        | niveauOne K =>
            have hscalars := crossNiveauProfileCharacterPair_eq_implies_scalar
              (by omega) hf chars sigma' sigma K J hJ hpair
            exact False.elim (hnonscalar hscalars.2)
        | niveauTwo K hK =>
            rw [mem_compatibleProfiles_iff]
            exact ⟨.niveauTwo K hK, rfl, hpair.symm⟩

/-- Containment always makes every niveau-one source profile compatible,
independently of whether the target weight is critical. -/
-- KLSposet.niveauOne_mem_compatibleProfiles_of_subset formalizes \label{cor:contain-profiles} in poset.tex.
theorem niveauOne_mem_compatibleProfiles_of_subset
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 3 ≤ p) (hf : 2 ≤ f) (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f)
    (hsubset : semisimpleCharacterSet (by omega) hf chars sigma ⊆
      semisimpleCharacterSet (by omega) hf chars sigma')
    (J : Set (ZMod f)) :
    Profile.niveauOne J ∈
      compatibleProfiles (by omega) hf chars sigma sigma' := by
  have hsource : profileCharacterPair (by omega) hf chars sigma
        (.niveauOne J) ∈ semisimpleCharacterSet (by omega) hf chars sigma :=
    ⟨.niveauOne J, rfl⟩
  rcases hsubset hsource with ⟨K, hpair⟩
  cases K with
  | niveauOne K =>
      rw [mem_compatibleProfiles_iff]
      exact ⟨.niveauOne K, rfl, hpair.symm⟩
  | niveauTwo K hK =>
      have hscalars := crossNiveauProfileCharacterPair_eq_implies_scalar
        (by omega) hf chars sigma sigma' J K hK hpair.symm
      rcases scalar_niveauOneProfileCharacterPair_eq_niveauTwo hp hf chars
          sigma' K hK hscalars.2 with ⟨L, hconvert⟩
      rw [mem_compatibleProfiles_iff]
      refine ⟨.niveauOne L, rfl, ?_⟩
      exact hpair.symm.trans hconvert.symm

/-- If containment fails to make a niveau-two source profile compatible,
then its source character pair must be scalar: any target witness of the
same niveau would give compatibility, so containment can only supply an
opposite-niveau witness. -/
-- KLSposet.niveauTwoProfileCharacterPair_isScalar_of_subset_of_not_compatible formalizes \label{cor:contain-profiles} in poset.tex.
theorem niveauTwoProfileCharacterPair_isScalar_of_subset_of_not_compatible
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 3 ≤ p) (hf : 2 ≤ f) (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f)
    (hsubset : semisimpleCharacterSet (by omega) hf chars sigma ⊆
      semisimpleCharacterSet (by omega) hf chars sigma')
    (P : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ P ↔ i + f ∉ P)
    (hNotCompatible : Profile.niveauTwo P hComplementary ∉
      compatibleProfiles (by omega) hf chars sigma sigma') :
    (profileCharacterPair (by omega) hf chars sigma
      (.niveauTwo P hComplementary)).IsScalar := by
  have hsource : profileCharacterPair (by omega) hf chars sigma
        (.niveauTwo P hComplementary) ∈
      semisimpleCharacterSet (by omega) hf chars sigma :=
    ⟨.niveauTwo P hComplementary, rfl⟩
  rcases hsubset hsource with ⟨K, hpair⟩
  cases K with
  | niveauOne K =>
      exact (crossNiveauProfileCharacterPair_eq_implies_scalar
        (by omega) hf chars sigma' sigma K P hComplementary hpair).2
  | niveauTwo K hK =>
      exfalso
      apply hNotCompatible
      rw [mem_compatibleProfiles_iff]
      exact ⟨.niveauTwo K hK, rfl, hpair.symm⟩

namespace Pinning

/-- The pinned carry `x_i^J`, selected from the unique carry supplied by the
carry equation lemma. -/
noncomputable def carry {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Profile f) (hJ : J ∈ compatibleProfiles hp hf chars sigma sigma') :
    J.Index → Int :=
  Classical.choose
    (profileCarryEquation_existsUnique_of_pair_eq hp hf chars sigma sigma'
      J (pin.target J hJ) (pin.target_niveau J hJ) (pin.target_pair_eq J hJ))

/-- The pinned carry satisfies the manuscript's carry equation. -/
theorem carry_spec {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Profile f) (hJ : J ∈ compatibleProfiles hp hf chars sigma sigma') :
    ProfileCarryEquation hf sigma sigma' J (pin.target J hJ)
      (pin.target_niveau J hJ) (pin.carry J hJ) :=
  (Classical.choose_spec
    (profileCarryEquation_existsUnique_of_pair_eq hp hf chars sigma sigma'
      J (pin.target J hJ) (pin.target_niveau J hJ) (pin.target_pair_eq J hJ))).1

/-- Any carry satisfying the pinned carry equation equals the pinned carry. -/
theorem carry_unique {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Profile f) (hJ : J ∈ compatibleProfiles hp hf chars sigma sigma')
    (x : J.Index → Int)
    (hx : ProfileCarryEquation hf sigma sigma' J (pin.target J hJ)
      (pin.target_niveau J hJ) x) :
    x = pin.carry J hJ :=
  (Classical.choose_spec
    (profileCarryEquation_existsUnique_of_pair_eq hp hf chars sigma sigma'
      J (pin.target J hJ) (pin.target_niveau J hJ) (pin.target_pair_eq J hJ))).2 x hx

/-- The target selected for a niveau-one source profile is itself niveau one. -/
theorem target_eq_niveauOne {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈ compatibleProfiles hp hf chars sigma sigma') :
    ∃ K : Set (ZMod f), pin.target (.niveauOne J) hJ = .niveauOne K := by
  have hNiveau := pin.target_niveau (.niveauOne J) hJ
  cases htarget : pin.target (.niveauOne J) hJ with
  | niveauOne K => exact ⟨K, rfl⟩
  | niveauTwo K hK => simp [Profile.niveau, htarget] at hNiveau

/-- The target selected for a niveau-two source profile is itself niveau two. -/
theorem target_eq_niveauTwo {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f))) (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma') :
    ∃ (K : Set (ZMod (2 * f))) (hK : ∀ i, i ∈ K ↔ i + f ∉ K),
      pin.target (.niveauTwo J hComplementary) hJ = .niveauTwo K hK := by
  have hNiveau := pin.target_niveau (.niveauTwo J hComplementary) hJ
  cases htarget : pin.target (.niveauTwo J hComplementary) hJ with
  | niveauOne K => simp [Profile.niveau, htarget] at hNiveau
  | niveauTwo K hK => exact ⟨K, hK, rfl⟩

/-- The niveau-one target carrier selected by a pinning. -/
noncomputable def niveauOneTarget {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈ compatibleProfiles hp hf chars sigma sigma') :
    Set (ZMod f) :=
  Classical.choose (pin.target_eq_niveauOne J hJ)

/-- The extracted niveau-one carrier represents the target chosen by the pinning. -/
theorem niveauOneTarget_spec {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈ compatibleProfiles hp hf chars sigma sigma') :
    pin.target (.niveauOne J) hJ = .niveauOne (pin.niveauOneTarget J hJ) :=
  Classical.choose_spec (pin.target_eq_niveauOne J hJ)

/-- The niveau-two target carrier selected by a pinning. -/
noncomputable def niveauTwoTarget {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f))) (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma') : Set (ZMod (2 * f)) :=
  Classical.choose (pin.target_eq_niveauTwo J hComplementary hJ)

/-- The target carrier extracted in niveau two is complementary. -/
theorem niveauTwoTarget_complementary {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f))) (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma') :
    ∀ i, i ∈ pin.niveauTwoTarget J hComplementary hJ ↔
      i + f ∉ pin.niveauTwoTarget J hComplementary hJ :=
  Classical.choose (Classical.choose_spec
    (pin.target_eq_niveauTwo J hComplementary hJ))

/-- The extracted niveau-two carrier represents the target chosen by the pinning. -/
theorem niveauTwoTarget_spec {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f))) (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma') :
    pin.target (.niveauTwo J hComplementary) hJ =
      .niveauTwo (pin.niveauTwoTarget J hComplementary hJ)
        (pin.niveauTwoTarget_complementary J hComplementary hJ) := by
  exact Classical.choose_spec (Classical.choose_spec
    (pin.target_eq_niveauTwo J hComplementary hJ))

/-- The unique carry attached by the pinning to a niveau-one profile. -/
noncomputable def pinnedNiveauOneCarry {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈ compatibleProfiles hp hf chars sigma sigma') :
    ZMod f → Int :=
  Classical.choose (niveauOneCarryEquation_existsUnique_of_pair_eq hp hf chars
    sigma sigma' J (pin.niveauOneTarget J hJ) (by
      rw [← pin.niveauOneTarget_spec J hJ]
      exact pin.target_pair_eq (.niveauOne J) hJ))

/-- The specialized niveau-one carry satisfies its pinned carry equation. -/
theorem pinnedNiveauOneCarry_spec {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈ compatibleProfiles hp hf chars sigma sigma') :
    CarryEquation p
      (niveauOneCarryInput sigma sigma' J (pin.niveauOneTarget J hJ))
      (pin.pinnedNiveauOneCarry J hJ) := by
  unfold pinnedNiveauOneCarry
  exact (Classical.choose_spec
    (niveauOneCarryEquation_existsUnique_of_pair_eq hp hf chars sigma sigma' J
      (pin.niveauOneTarget J hJ) (by
        rw [← pin.niveauOneTarget_spec J hJ]
        exact pin.target_pair_eq (.niveauOne J) hJ))).1

/-- The unique carry attached by the pinning to a niveau-two profile. -/
noncomputable def pinnedNiveauTwoCarry {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f))) (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma') : ZMod (2 * f) → Int :=
  Classical.choose (niveauTwoCarryEquation_existsUnique_of_pair_eq hp hf chars
    sigma sigma' J (pin.niveauTwoTarget J hComplementary hJ) hComplementary
    (pin.niveauTwoTarget_complementary J hComplementary hJ) (by
      rw [← pin.niveauTwoTarget_spec J hComplementary hJ]
      exact pin.target_pair_eq (.niveauTwo J hComplementary) hJ))

/-- The specialized niveau-two carry satisfies its pinned carry equation. -/
theorem pinnedNiveauTwoCarry_spec {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f))) (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma') :
    CarryEquation p
      (niveauTwoCarryInput hf sigma sigma' J
        (pin.niveauTwoTarget J hComplementary hJ) hComplementary
        (pin.niveauTwoTarget_complementary J hComplementary hJ))
      (pin.pinnedNiveauTwoCarry J hComplementary hJ) := by
  unfold pinnedNiveauTwoCarry
  exact (Classical.choose_spec
    (niveauTwoCarryEquation_existsUnique_of_pair_eq hp hf chars sigma sigma' J
      (pin.niveauTwoTarget J hComplementary hJ) hComplementary
      (pin.niveauTwoTarget_complementary J hComplementary hJ) (by
        rw [← pin.niveauTwoTarget_spec J hComplementary hJ]
        exact pin.target_pair_eq (.niveauTwo J hComplementary) hJ))).1

/-- The specialized pinned carry on the index type of its source profile. -/
noncomputable def sameNiveauCarry {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma') :
    (J : Profile f) → J ∈ compatibleProfiles hp hf chars sigma sigma' →
      J.Index → Int
  | .niveauOne J, hJ => pin.pinnedNiveauOneCarry J hJ
  | .niveauTwo J hComplementary, hJ =>
      pin.pinnedNiveauTwoCarry J hComplementary hJ

/-- The carry pinned at the empty niveau-one profile, periodically extended
when it is compared with a niveau-two profile.  This is the manuscript's
abbreviation `x_i = x_i^emptyset`. -/
noncomputable def baseCarryAt {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma') :
    (J : Profile f) → J.Index → Int
  | .niveauOne _, i => pin.pinnedNiveauOneCarry ∅ hEmpty i
  | .niveauTwo _ _, i =>
      pin.pinnedNiveauOneCarry ∅ hEmpty (periodicIndex hf i)

/-- Half the sum of the pinned carry for `J` and the periodically interpreted
empty-profile carry. -/
noncomputable def pairedCarrySum {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Profile f) (hJ : J ∈ compatibleProfiles hp hf chars sigma sigma')
    (i : J.Index) : Int :=
  (pin.sameNiveauCarry J hJ i + pin.baseCarryAt hEmpty J i) / 2

/-- Half the difference between the pinned carry for `J` and the periodically
interpreted empty-profile carry. -/
noncomputable def pairedCarryDifference {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Profile f) (hJ : J ∈ compatibleProfiles hp hf chars sigma sigma')
    (i : J.Index) : Int :=
  (pin.sameNiveauCarry J hJ i - pin.baseCarryAt hEmpty J i) / 2

/-- The pinned carry for any compatible profile has the same parity as the
empty-profile carry, periodically interpreted in niveau two. -/
theorem pairedCarry_difference_even {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Profile f) (hJ : J ∈ compatibleProfiles hp hf chars sigma sigma') :
    ∀ i, Even (pin.sameNiveauCarry J hJ i - pin.baseCarryAt hEmpty J i) := by
  have hpairEmpty :
      profileCharacterPair hp hf chars sigma (.niveauOne ∅) =
        profileCharacterPair hp hf chars sigma'
          (.niveauOne (pin.niveauOneTarget ∅ hEmpty)) := by
    rw [← pin.niveauOneTarget_spec ∅ hEmpty]
    exact pin.target_pair_eq (.niveauOne (∅ : Set (ZMod f))) hEmpty
  have hcarryEmpty := pin.pinnedNiveauOneCarry_spec ∅ hEmpty
  cases J with
  | niveauOne J =>
      have hpair :
          profileCharacterPair hp hf chars sigma (.niveauOne J) =
            profileCharacterPair hp hf chars sigma'
              (.niveauOne (pin.niveauOneTarget J hJ)) := by
        rw [← pin.niveauOneTarget_spec J hJ]
        exact pin.target_pair_eq (.niveauOne J) hJ
      have hcarry := pin.pinnedNiveauOneCarry_spec J hJ
      simpa only [sameNiveauCarry, baseCarryAt] using
        niveauOneCarryEquation_sameParity_of_pair_eq hp hf chars sigma sigma'
          J (pin.niveauOneTarget J hJ) ∅ (pin.niveauOneTarget ∅ hEmpty)
          hpair hpairEmpty hcarry hcarryEmpty
  | niveauTwo J hComplementary =>
      have hpair :
          profileCharacterPair hp hf chars sigma (.niveauTwo J hComplementary) =
            profileCharacterPair hp hf chars sigma'
              (.niveauTwo (pin.niveauTwoTarget J hComplementary hJ)
                (pin.niveauTwoTarget_complementary J hComplementary hJ)) := by
        rw [← pin.niveauTwoTarget_spec J hComplementary hJ]
        exact pin.target_pair_eq (.niveauTwo J hComplementary) hJ
      have hcarry := pin.pinnedNiveauTwoCarry_spec J hComplementary hJ
      intro i
      have hparity := crossNiveauCarryEquation_sameParity_of_pair_eq hp hf chars
        sigma sigma' ∅ (pin.niveauOneTarget ∅ hEmpty) J
        (pin.niveauTwoTarget J hComplementary hJ) hComplementary
        (pin.niveauTwoTarget_complementary J hComplementary hJ) hpairEmpty hpair
        hcarryEmpty hcarry i
      rcases hparity with ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      simp only [sameNiveauCarry, baseCarryAt]
      omega

/-- The sum variable really is an integral half-sum. -/
theorem two_mul_pairedCarrySum {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Profile f) (hJ : J ∈ compatibleProfiles hp hf chars sigma sigma')
    (i : J.Index) :
    2 * pin.pairedCarrySum hEmpty J hJ i =
      pin.sameNiveauCarry J hJ i + pin.baseCarryAt hEmpty J i := by
  rcases pin.pairedCarry_difference_even hEmpty J hJ i with ⟨k, hk⟩
  simp only [pairedCarrySum]
  omega

/-- The difference variable really is an integral half-difference. -/
theorem two_mul_pairedCarryDifference {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Profile f) (hJ : J ∈ compatibleProfiles hp hf chars sigma sigma')
    (i : J.Index) :
    2 * pin.pairedCarryDifference hEmpty J hJ i =
      pin.sameNiveauCarry J hJ i - pin.baseCarryAt hEmpty J i := by
  rcases pin.pairedCarry_difference_even hEmpty J hJ i with ⟨k, hk⟩
  simp only [pairedCarryDifference]
  omega

/-- The sum of the niveau-one carry equation for `J` and the equation pinned
at the empty profile, divided by two. -/
-- KLSposet.Pinning.niveauOnePairedCarrySumEquation formalizes \label{eq:sum-cx} in poset.tex.
theorem niveauOnePairedCarrySumEquation {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈ compatibleProfiles hp hf chars sigma sigma') :
    ∀ i : ZMod f,
      ((Profile.niveauOne (pin.niveauOneTarget J hJ)).sign i +
          (Profile.niveauOne (pin.niveauOneTarget ∅ hEmpty)).sign i) / 2 *
          (sigma'.u i : Int) -
        ((Profile.niveauOne Jᶜ).indicator i : Int) * (sigma.u i : Int) =
      (p : Int) * pin.pairedCarrySum hEmpty (.niveauOne J) hJ (i - 1) -
        pin.pairedCarrySum hEmpty (.niveauOne J) hJ i := by
  intro i
  classical
  have hCarry := pin.pinnedNiveauOneCarry_spec J hJ i
  have hBase := pin.pinnedNiveauOneCarry_spec ∅ hEmpty i
  have hSumPrev :=
    pin.two_mul_pairedCarrySum hEmpty (.niveauOne J) hJ (i - 1)
  have hSum := pin.two_mul_pairedCarrySum hEmpty (.niveauOne J) hJ i
  simp only [sameNiveauCarry, baseCarryAt] at hSumPrev hSum
  have hScaledSumPrev := congrArg (fun z : Int ↦ (p : Int) * z) hSumPrev
  have hRaw :
      (niveauOneCarryInput sigma sigma' J (pin.niveauOneTarget J hJ) i +
          niveauOneCarryInput sigma sigma' ∅ (pin.niveauOneTarget ∅ hEmpty) i) / 2 =
        (p : Int) * pin.pairedCarrySum hEmpty (.niveauOne J) hJ (i - 1) -
          pin.pairedCarrySum hEmpty (.niveauOne J) hJ i := by
    simp only [sub_eq_add_neg, add_comm] at hCarry hBase hScaledSumPrev hSum ⊢
    ring_nf at hCarry hBase hScaledSumPrev hSum ⊢
    omega
  rw [← hRaw]
  by_cases hiJ : i ∈ J <;>
    by_cases hiTarget : i ∈ pin.niveauOneTarget J hJ <;>
      by_cases hiBase : i ∈ pin.niveauOneTarget ∅ hEmpty <;>
        simp [niveauOneCarryInput, Profile.sign, Profile.indicator,
          Profile.Contains, Profile.set, hiJ, hiTarget, hiBase] <;>
        omega

/-- The difference of the niveau-one carry equation for `J` and the equation
pinned at the empty profile, divided by two. -/
-- KLSposet.Pinning.niveauOnePairedCarryDifferenceEquation formalizes \label{eq:diff-cx} in poset.tex.
theorem niveauOnePairedCarryDifferenceEquation {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈ compatibleProfiles hp hf chars sigma sigma') :
    ∀ i : ZMod f,
      ((Profile.niveauOne (pin.niveauOneTarget J hJ)).sign i -
          (Profile.niveauOne (pin.niveauOneTarget ∅ hEmpty)).sign i) / 2 *
          (sigma'.u i : Int) +
        ((Profile.niveauOne J).indicator i : Int) * (sigma.u i : Int) =
      (p : Int) * pin.pairedCarryDifference hEmpty (.niveauOne J) hJ (i - 1) -
        pin.pairedCarryDifference hEmpty (.niveauOne J) hJ i := by
  intro i
  classical
  have hCarry := pin.pinnedNiveauOneCarry_spec J hJ i
  have hBase := pin.pinnedNiveauOneCarry_spec ∅ hEmpty i
  have hDifferencePrev :=
    pin.two_mul_pairedCarryDifference hEmpty (.niveauOne J) hJ (i - 1)
  have hDifference :=
    pin.two_mul_pairedCarryDifference hEmpty (.niveauOne J) hJ i
  simp only [sameNiveauCarry, baseCarryAt] at hDifferencePrev hDifference
  have hScaledDifferencePrev :=
    congrArg (fun z : Int ↦ (p : Int) * z) hDifferencePrev
  have hRaw :
      (niveauOneCarryInput sigma sigma' J (pin.niveauOneTarget J hJ) i -
          niveauOneCarryInput sigma sigma' ∅ (pin.niveauOneTarget ∅ hEmpty) i) / 2 =
        (p : Int) * pin.pairedCarryDifference hEmpty (.niveauOne J) hJ (i - 1) -
          pin.pairedCarryDifference hEmpty (.niveauOne J) hJ i := by
    simp only [sub_eq_add_neg, add_comm]
      at hCarry hBase hScaledDifferencePrev hDifference ⊢
    ring_nf at hCarry hBase hScaledDifferencePrev hDifference ⊢
    omega
  rw [← hRaw]
  by_cases hiJ : i ∈ J <;>
    by_cases hiTarget : i ∈ pin.niveauOneTarget J hJ <;>
      by_cases hiBase : i ∈ pin.niveauOneTarget ∅ hEmpty <;>
        simp [niveauOneCarryInput, Profile.sign, Profile.indicator,
          Profile.Contains, Profile.set, hiJ, hiTarget, hiBase] <;>
        omega

/-- The sum of a niveau-two carry equation and the periodically extended
equation pinned at the empty niveau-one profile, divided by two. -/
-- KLSposet.Pinning.niveauTwoPairedCarrySumEquation formalizes \label{eq:sum-cx} in poset.tex.
theorem niveauTwoPairedCarrySumEquation {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma') :
    ∀ i : ZMod (2 * f),
      ((Profile.niveauTwo (pin.niveauTwoTarget J hComplementary hJ)
            (pin.niveauTwoTarget_complementary J hComplementary hJ)).sign i +
          (Profile.niveauOne (pin.niveauOneTarget ∅ hEmpty)).sign
            (periodicIndex hf i)) / 2 * (sigma'.periodicU hf i : Int) -
        ((Profile.niveauTwo J hComplementary).compl.indicator i : Int) *
          (sigma.periodicU hf i : Int) =
      (p : Int) *
          pin.pairedCarrySum hEmpty (.niveauTwo J hComplementary) hJ (i - 1) -
        pin.pairedCarrySum hEmpty (.niveauTwo J hComplementary) hJ i := by
  intro i
  classical
  have hCarry := pin.pinnedNiveauTwoCarry_spec J hComplementary hJ i
  have hBase :=
    carryEquation_periodicExtend hf
      (pin.pinnedNiveauOneCarry_spec ∅ hEmpty) i
  have hSumPrev :=
    pin.two_mul_pairedCarrySum hEmpty (.niveauTwo J hComplementary) hJ (i - 1)
  have hSum :=
    pin.two_mul_pairedCarrySum hEmpty (.niveauTwo J hComplementary) hJ i
  simp only [sameNiveauCarry, baseCarryAt] at hSumPrev hSum
  have hScaledSumPrev := congrArg (fun z : Int ↦ (p : Int) * z) hSumPrev
  have hRaw :
      (niveauTwoCarryInput hf sigma sigma' J
            (pin.niveauTwoTarget J hComplementary hJ) hComplementary
            (pin.niveauTwoTarget_complementary J hComplementary hJ) i +
          periodicExtend hf
            (niveauOneCarryInput sigma sigma' ∅
              (pin.niveauOneTarget ∅ hEmpty)) i) / 2 =
        (p : Int) *
            pin.pairedCarrySum hEmpty (.niveauTwo J hComplementary) hJ (i - 1) -
          pin.pairedCarrySum hEmpty (.niveauTwo J hComplementary) hJ i := by
    simp only [periodicExtend] at hBase hScaledSumPrev hSum ⊢
    simp only [sub_eq_add_neg, add_comm] at hCarry hBase hScaledSumPrev hSum ⊢
    ring_nf at hCarry hBase hScaledSumPrev hSum ⊢
    omega
  rw [← hRaw]
  by_cases hiJ : i ∈ J <;>
    by_cases hiTarget : i ∈ pin.niveauTwoTarget J hComplementary hJ <;>
      by_cases hiBase : periodicIndex hf i ∈ pin.niveauOneTarget ∅ hEmpty <;>
        simp [niveauTwoCarryInput, periodicExtend, niveauOneCarryInput,
          PhantomWeight.periodicU, Profile.compl, Profile.sign, Profile.indicator,
          Profile.Contains, Profile.set, hiJ, hiTarget, hiBase] <;>
        omega

/-- The difference of a niveau-two carry equation and the periodically
extended equation pinned at the empty niveau-one profile, divided by two. -/
-- KLSposet.Pinning.niveauTwoPairedCarryDifferenceEquation formalizes \label{eq:diff-cx} in poset.tex.
theorem niveauTwoPairedCarryDifferenceEquation {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma') :
    ∀ i : ZMod (2 * f),
      ((Profile.niveauTwo (pin.niveauTwoTarget J hComplementary hJ)
            (pin.niveauTwoTarget_complementary J hComplementary hJ)).sign i -
          (Profile.niveauOne (pin.niveauOneTarget ∅ hEmpty)).sign
            (periodicIndex hf i)) / 2 * (sigma'.periodicU hf i : Int) +
        ((Profile.niveauTwo J hComplementary).indicator i : Int) *
          (sigma.periodicU hf i : Int) =
      (p : Int) * pin.pairedCarryDifference hEmpty
          (.niveauTwo J hComplementary) hJ (i - 1) -
        pin.pairedCarryDifference hEmpty (.niveauTwo J hComplementary) hJ i := by
  intro i
  classical
  have hCarry := pin.pinnedNiveauTwoCarry_spec J hComplementary hJ i
  have hBase :=
    carryEquation_periodicExtend hf
      (pin.pinnedNiveauOneCarry_spec ∅ hEmpty) i
  have hDifferencePrev :=
    pin.two_mul_pairedCarryDifference hEmpty
      (.niveauTwo J hComplementary) hJ (i - 1)
  have hDifference :=
    pin.two_mul_pairedCarryDifference hEmpty
      (.niveauTwo J hComplementary) hJ i
  simp only [sameNiveauCarry, baseCarryAt] at hDifferencePrev hDifference
  have hScaledDifferencePrev :=
    congrArg (fun z : Int ↦ (p : Int) * z) hDifferencePrev
  have hRaw :
      (niveauTwoCarryInput hf sigma sigma' J
            (pin.niveauTwoTarget J hComplementary hJ) hComplementary
            (pin.niveauTwoTarget_complementary J hComplementary hJ) i -
          periodicExtend hf
            (niveauOneCarryInput sigma sigma' ∅
              (pin.niveauOneTarget ∅ hEmpty)) i) / 2 =
        (p : Int) * pin.pairedCarryDifference hEmpty
            (.niveauTwo J hComplementary) hJ (i - 1) -
          pin.pairedCarryDifference hEmpty (.niveauTwo J hComplementary) hJ i := by
    simp only [periodicExtend]
      at hBase hScaledDifferencePrev hDifference ⊢
    simp only [sub_eq_add_neg, add_comm]
      at hCarry hBase hScaledDifferencePrev hDifference ⊢
    ring_nf at hCarry hBase hScaledDifferencePrev hDifference ⊢
    omega
  rw [← hRaw]
  by_cases hiJ : i ∈ J <;>
    by_cases hiTarget : i ∈ pin.niveauTwoTarget J hComplementary hJ <;>
      by_cases hiBase : periodicIndex hf i ∈ pin.niveauOneTarget ∅ hEmpty <;>
        simp [niveauTwoCarryInput, periodicExtend, niveauOneCarryInput,
          PhantomWeight.periodicU, Profile.sign, Profile.indicator,
          Profile.Contains, Profile.set, hiJ, hiTarget, hiBase] <;>
        omega

/-- At every niveau-one index, equality or opposition of the two target
signs selects one of the manuscript's two carry alternatives. -/
-- KLSposet.Pinning.niveauOnePairedCarryAlternative formalizes \label{lem:alt} in poset.tex.
theorem niveauOnePairedCarryAlternative {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈ compatibleProfiles hp hf chars sigma sigma') :
    ∀ i : ZMod f,
      (-(((Profile.niveauOne Jᶜ).indicator i : Int) * (sigma.u i : Int)) =
          (p : Int) * pin.pairedCarrySum hEmpty (.niveauOne J) hJ (i - 1) -
            pin.pairedCarrySum hEmpty (.niveauOne J) hJ i) ∨
        (((Profile.niveauOne J).indicator i : Int) * (sigma.u i : Int) =
          (p : Int) *
              pin.pairedCarryDifference hEmpty (.niveauOne J) hJ (i - 1) -
            pin.pairedCarryDifference hEmpty (.niveauOne J) hJ i) := by
  intro i
  classical
  have hSum := pin.niveauOnePairedCarrySumEquation hEmpty J hJ i
  have hDifference :=
    pin.niveauOnePairedCarryDifferenceEquation hEmpty J hJ i
  by_cases hiTarget : i ∈ pin.niveauOneTarget J hJ
  · have hTargetSign :
        (Profile.niveauOne (pin.niveauOneTarget J hJ)).sign i = -1 := by
      simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hiTarget]
    by_cases hiBase : i ∈ pin.niveauOneTarget ∅ hEmpty
    · have hBaseSign :
          (Profile.niveauOne (pin.niveauOneTarget ∅ hEmpty)).sign i = -1 := by
        simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hiBase]
      rw [hTargetSign, hBaseSign] at hDifference
      norm_num at hDifference
      exact Or.inr hDifference
    · have hBaseSign :
          (Profile.niveauOne (pin.niveauOneTarget ∅ hEmpty)).sign i = 1 := by
        simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hiBase]
      rw [hTargetSign, hBaseSign] at hSum
      norm_num at hSum
      exact Or.inl hSum
  · have hTargetSign :
        (Profile.niveauOne (pin.niveauOneTarget J hJ)).sign i = 1 := by
      simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hiTarget]
    by_cases hiBase : i ∈ pin.niveauOneTarget ∅ hEmpty
    · have hBaseSign :
          (Profile.niveauOne (pin.niveauOneTarget ∅ hEmpty)).sign i = -1 := by
        simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hiBase]
      rw [hTargetSign, hBaseSign] at hSum
      norm_num at hSum
      exact Or.inl hSum
    · have hBaseSign :
          (Profile.niveauOne (pin.niveauOneTarget ∅ hEmpty)).sign i = 1 := by
        simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hiBase]
      rw [hTargetSign, hBaseSign] at hDifference
      norm_num at hDifference
      exact Or.inr hDifference

/-- At every niveau-two index, equality or opposition of the target sign and
the periodically read empty-profile target sign selects one alternative. -/
-- KLSposet.Pinning.niveauTwoPairedCarryAlternative formalizes \label{lem:alt} in poset.tex.
theorem niveauTwoPairedCarryAlternative {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma') :
    ∀ i : ZMod (2 * f),
      (-(((Profile.niveauTwo J hComplementary).compl.indicator i : Int) *
          (sigma.periodicU hf i : Int)) =
        (p : Int) *
            pin.pairedCarrySum hEmpty (.niveauTwo J hComplementary) hJ (i - 1) -
          pin.pairedCarrySum hEmpty (.niveauTwo J hComplementary) hJ i) ∨
      (((Profile.niveauTwo J hComplementary).indicator i : Int) *
          (sigma.periodicU hf i : Int) =
        (p : Int) * pin.pairedCarryDifference hEmpty
            (.niveauTwo J hComplementary) hJ (i - 1) -
          pin.pairedCarryDifference hEmpty (.niveauTwo J hComplementary) hJ i) := by
  intro i
  classical
  have hSum :=
    pin.niveauTwoPairedCarrySumEquation hEmpty J hComplementary hJ i
  have hDifference :=
    pin.niveauTwoPairedCarryDifferenceEquation hEmpty J hComplementary hJ i
  by_cases hiTarget : i ∈ pin.niveauTwoTarget J hComplementary hJ
  · have hTargetSign :
        (Profile.niveauTwo (pin.niveauTwoTarget J hComplementary hJ)
          (pin.niveauTwoTarget_complementary J hComplementary hJ)).sign i = -1 := by
      simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hiTarget]
    by_cases hiBase : periodicIndex hf i ∈ pin.niveauOneTarget ∅ hEmpty
    · have hBaseSign :
          (Profile.niveauOne (pin.niveauOneTarget ∅ hEmpty)).sign
            (periodicIndex hf i) = -1 := by
        simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hiBase]
      rw [hTargetSign, hBaseSign] at hDifference
      norm_num at hDifference
      exact Or.inr hDifference
    · have hBaseSign :
          (Profile.niveauOne (pin.niveauOneTarget ∅ hEmpty)).sign
            (periodicIndex hf i) = 1 := by
        simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hiBase]
      rw [hTargetSign, hBaseSign] at hSum
      norm_num at hSum
      exact Or.inl hSum
  · have hTargetSign :
        (Profile.niveauTwo (pin.niveauTwoTarget J hComplementary hJ)
          (pin.niveauTwoTarget_complementary J hComplementary hJ)).sign i = 1 := by
      simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hiTarget]
    by_cases hiBase : periodicIndex hf i ∈ pin.niveauOneTarget ∅ hEmpty
    · have hBaseSign :
          (Profile.niveauOne (pin.niveauOneTarget ∅ hEmpty)).sign
            (periodicIndex hf i) = -1 := by
        simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hiBase]
      rw [hTargetSign, hBaseSign] at hSum
      norm_num at hSum
      exact Or.inl hSum
    · have hBaseSign :
          (Profile.niveauOne (pin.niveauOneTarget ∅ hEmpty)).sign
            (periodicIndex hf i) = 1 := by
        simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hiBase]
      rw [hTargetSign, hBaseSign] at hDifference
      norm_num at hDifference
      exact Or.inr hDifference

/-- For a niveau-one profile, the alternative whose indicator vanishes is
written as a homogeneous recurrence. This is the first observation at
poset.tex lines 1003--1005. -/
theorem niveauOnePairedCarryAlternative_normalized {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈ compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod f) :
    (i ∈ J →
      ((p : Int) * pin.pairedCarrySum hEmpty (.niveauOne J) hJ (i - 1) =
          pin.pairedCarrySum hEmpty (.niveauOne J) hJ i) ∨
        ((sigma.u i : Int) =
          (p : Int) *
              pin.pairedCarryDifference hEmpty (.niveauOne J) hJ (i - 1) -
            pin.pairedCarryDifference hEmpty (.niveauOne J) hJ i)) ∧
    (i ∉ J →
      (-(sigma.u i : Int) =
          (p : Int) * pin.pairedCarrySum hEmpty (.niveauOne J) hJ (i - 1) -
            pin.pairedCarrySum hEmpty (.niveauOne J) hJ i) ∨
        ((p : Int) *
            pin.pairedCarryDifference hEmpty (.niveauOne J) hJ (i - 1) =
          pin.pairedCarryDifference hEmpty (.niveauOne J) hJ i)) := by
  classical
  have hAlternative := pin.niveauOnePairedCarryAlternative hEmpty J hJ i
  constructor
  · intro hi
    rcases hAlternative with hSum | hDifference
    · left
      simp [Profile.indicator, Profile.Contains, Profile.set, hi] at hSum
      omega
    · right
      simpa [Profile.indicator, Profile.Contains, Profile.set, hi] using hDifference
  · intro hi
    rcases hAlternative with hSum | hDifference
    · left
      simpa [Profile.indicator, Profile.Contains, Profile.set, hi] using hSum
    · right
      simp [Profile.indicator, Profile.Contains, Profile.set, hi] at hDifference
      omega

/-- For a niveau-two profile, the alternative whose indicator vanishes is
written as a homogeneous recurrence. -/
theorem niveauTwoPairedCarryAlternative_normalized {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod (2 * f)) :
    (i ∈ J →
      ((p : Int) *
            pin.pairedCarrySum hEmpty (.niveauTwo J hComplementary) hJ (i - 1) =
          pin.pairedCarrySum hEmpty (.niveauTwo J hComplementary) hJ i) ∨
        ((sigma.periodicU hf i : Int) =
          (p : Int) * pin.pairedCarryDifference hEmpty
              (.niveauTwo J hComplementary) hJ (i - 1) -
            pin.pairedCarryDifference hEmpty (.niveauTwo J hComplementary) hJ i)) ∧
    (i ∉ J →
      (-(sigma.periodicU hf i : Int) =
          (p : Int) *
              pin.pairedCarrySum hEmpty (.niveauTwo J hComplementary) hJ (i - 1) -
            pin.pairedCarrySum hEmpty (.niveauTwo J hComplementary) hJ i) ∨
        ((p : Int) * pin.pairedCarryDifference hEmpty
              (.niveauTwo J hComplementary) hJ (i - 1) =
          pin.pairedCarryDifference hEmpty (.niveauTwo J hComplementary) hJ i)) := by
  classical
  have hAlternative :=
    pin.niveauTwoPairedCarryAlternative hEmpty J hComplementary hJ i
  constructor
  · intro hi
    rcases hAlternative with hSum | hDifference
    · left
      simp [Profile.compl, Profile.indicator, Profile.Contains, Profile.set, hi]
        at hSum
      omega
    · right
      simpa [Profile.indicator, Profile.Contains, Profile.set, hi] using hDifference
  · intro hi
    rcases hAlternative with hSum | hDifference
    · left
      simpa [Profile.compl, Profile.indicator, Profile.Contains, Profile.set, hi]
        using hSum
    · right
      simp [Profile.indicator, Profile.Contains, Profile.set, hi] at hDifference
      omega

/-- A homogeneous recurrence between two integers in `[-2, 2]` is zero when
the multiplier is at least three. -/
theorem boundedHomogeneousPair_eq_zero {p : Nat} (hp : 3 ≤ p) {a b : Int}
    (ha : |a| ≤ 2) (hb : |b| ≤ 2) (hrecurrence : (p : Int) * a = b) :
    a = 0 ∧ b = 0 := by
  rcases abs_le.mp ha with ⟨haLower, haUpper⟩
  rcases abs_le.mp hb with ⟨hbLower, hbUpper⟩
  interval_cases a <;> omega

/-- If the periodically interpreted empty-profile carry is negative, then
the paired half-sum is nonpositive and the paired half-difference is
nonnegative, provided both original carries have the manuscript's bounds. -/
theorem pairedCarry_sign_of_base_negative {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Profile f) (hJ : J ∈ compatibleProfiles hp hf chars sigma sigma')
    (i : J.Index)
    (hCarry : |pin.sameNiveauCarry J hJ i| ≤ 2)
    (hBase : |pin.baseCarryAt hEmpty J i| ≤ 2)
    (hNegative : pin.baseCarryAt hEmpty J i < 0) :
    pin.pairedCarrySum hEmpty J hJ i ≤ 0 ∧
      0 ≤ pin.pairedCarryDifference hEmpty J hJ i := by
  have hCarryBounds := abs_le.mp hCarry
  have hBaseBounds := abs_le.mp hBase
  have hSum := pin.two_mul_pairedCarrySum hEmpty J hJ i
  have hDifference := pin.two_mul_pairedCarryDifference hEmpty J hJ i
  constructor <;> omega

/-- The exceptional pair of phantom weights singled out in the carry lemma:
`p = 3`, both coordinate tuples are constantly three, and the determinant
exponents differ by the half-period twist. -/
def ExceptionalCarryPair {p f : Nat} (sigma sigma' : PhantomWeight p f) : Prop :=
  p = 3 ∧
    (∀ i, sigma.u i = 3) ∧
    (∀ i, sigma'.u i = 3) ∧
    sigma'.t - sigma.t =
      (((p ^ f - 1) / 2 : Nat) : ZMod (p ^ f - 1))

/-- A pinned niveau-one carry is sharply bounded by two unless the two
phantom weights form the exceptional pair. -/
theorem pinnedNiveauOneCarry_bound_or_exception {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈ compatibleProfiles hp hf chars sigma sigma') :
    (∀ i, |pin.pinnedNiveauOneCarry J hJ i| ≤ 2) ∨
      ExceptionalCarryPair sigma sigma' := by
  have hPair :
      profileCharacterPair hp hf chars sigma (.niveauOne J) =
        profileCharacterPair hp hf chars sigma'
          (.niveauOne (pin.niveauOneTarget J hJ)) := by
    rw [← pin.niveauOneTarget_spec J hJ]
    exact pin.target_pair_eq (.niveauOne J) hJ
  rcases niveauOneCarryEquation_bound_or_exception_with_twist_of_pair_eq
      hp3 hf chars sigma sigma' J (pin.niveauOneTarget J hJ) hPair
      (pin.pinnedNiveauOneCarry_spec J hJ) with hBound | hExceptional
  · exact Or.inl hBound
  · rcases hExceptional with ⟨hpEq, hu, hu', _hProfiles, ht⟩
    exact Or.inr ⟨hpEq, hu, hu', ht⟩

/-- Every pinned niveau-two carry is sharply bounded by two. -/
theorem pinnedNiveauTwoCarry_abs_le_two {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (J : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ J ↔ i + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma') :
    ∀ i, |pin.pinnedNiveauTwoCarry J hComplementary hJ i| ≤ 2 := by
  exact niveauTwoCarryEquation_abs_le_two_of_three_le hp3 hf sigma sigma' J
    (pin.niveauTwoTarget J hComplementary hJ) hComplementary
    (pin.niveauTwoTarget_complementary J hComplementary hJ)
    (pin.pinnedNiveauTwoCarry_spec J hComplementary hJ)

/-- A coordinatewise bound on the empty-profile carry remains valid after
its periodic interpretation on either profile index type. -/
theorem baseCarryAt_abs_le_two {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hBound : ∀ i, |pin.pinnedNiveauOneCarry ∅ hEmpty i| ≤ 2)
    (J : Profile f) : ∀ i, |pin.baseCarryAt hEmpty J i| ≤ 2 := by
  cases J with
  | niveauOne J =>
      intro i
      simpa only [baseCarryAt] using hBound i
  | niveauTwo J hComplementary =>
      intro i
      simpa only [baseCarryAt] using hBound (periodicIndex hf i)

/-- If both paired carries are bounded by two, then their integral half-sum
is bounded by two. -/
theorem pairedCarrySum_abs_le_two {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Profile f) (hJ : J ∈ compatibleProfiles hp hf chars sigma sigma')
    (hCarry : ∀ i, |pin.sameNiveauCarry J hJ i| ≤ 2)
    (hBase : ∀ i, |pin.baseCarryAt hEmpty J i| ≤ 2) :
    ∀ i, |pin.pairedCarrySum hEmpty J hJ i| ≤ 2 := by
  intro i
  have hCarryBounds := abs_le.mp (hCarry i)
  have hBaseBounds := abs_le.mp (hBase i)
  have hDouble := pin.two_mul_pairedCarrySum hEmpty J hJ i
  apply abs_le.mpr
  omega

/-- If both paired carries are bounded by two, then their integral
half-difference is bounded by two. -/
theorem pairedCarryDifference_abs_le_two {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Profile f) (hJ : J ∈ compatibleProfiles hp hf chars sigma sigma')
    (hCarry : ∀ i, |pin.sameNiveauCarry J hJ i| ≤ 2)
    (hBase : ∀ i, |pin.baseCarryAt hEmpty J i| ≤ 2) :
    ∀ i, |pin.pairedCarryDifference hEmpty J hJ i| ≤ 2 := by
  intro i
  have hCarryBounds := abs_le.mp (hCarry i)
  have hBaseBounds := abs_le.mp (hBase i)
  have hDouble := pin.two_mul_pairedCarryDifference hEmpty J hJ i
  apply abs_le.mpr
  omega

/-- The manuscript's paired half-sum and half-difference are both in
`[-2, 2]`, apart from its single exceptional pair of phantom weights. -/
theorem pairedCarry_bounds_or_exception {p f : Nat} {I A : Type*}
    [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Profile f) (hJ : J ∈ compatibleProfiles hp hf chars sigma sigma') :
    ((∀ i, |pin.pairedCarrySum hEmpty J hJ i| ≤ 2) ∧
        ∀ i, |pin.pairedCarryDifference hEmpty J hJ i| ≤ 2) ∨
      ExceptionalCarryPair sigma sigma' := by
  rcases pin.pinnedNiveauOneCarry_bound_or_exception hp3 ∅ hEmpty with
    hBase | hExceptional
  · have hBaseAt := pin.baseCarryAt_abs_le_two hEmpty hBase J
    cases J with
    | niveauOne J =>
        rcases pin.pinnedNiveauOneCarry_bound_or_exception hp3 J hJ with
          hCarry | hExceptional
        · exact Or.inl
            ⟨pin.pairedCarrySum_abs_le_two hEmpty (.niveauOne J) hJ hCarry hBaseAt,
              pin.pairedCarryDifference_abs_le_two hEmpty (.niveauOne J) hJ
                hCarry hBaseAt⟩
        · exact Or.inr hExceptional
    | niveauTwo J hComplementary =>
        have hCarry :=
          pin.pinnedNiveauTwoCarry_abs_le_two hp3 J hComplementary hJ
        exact Or.inl
          ⟨pin.pairedCarrySum_abs_le_two hEmpty (.niveauTwo J hComplementary) hJ
              hCarry hBaseAt,
            pin.pairedCarryDifference_abs_le_two hEmpty
              (.niveauTwo J hComplementary) hJ hCarry hBaseAt⟩
  · exact Or.inr hExceptional

/-- Outside the manuscript's exceptional pair, a negative base carry forces
the paired half-sum to be nonpositive and the paired half-difference to be
nonnegative, with no separate bound hypotheses. -/
theorem pairedCarry_sign_of_base_negative_of_not_exception
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Profile f) (hJ : J ∈ compatibleProfiles hp hf chars sigma sigma')
    (i : J.Index) (hNegative : pin.baseCarryAt hEmpty J i < 0) :
    pin.pairedCarrySum hEmpty J hJ i ≤ 0 ∧
      0 ≤ pin.pairedCarryDifference hEmpty J hJ i := by
  have hBaseCarry : ∀ k, |pin.pinnedNiveauOneCarry ∅ hEmpty k| ≤ 2 := by
    rcases pin.pinnedNiveauOneCarry_bound_or_exception hp3 ∅ hEmpty with
      hBound | hExceptional
    · exact hBound
    · exact False.elim (hNotExceptional hExceptional)
  have hBaseAt := pin.baseCarryAt_abs_le_two hEmpty hBaseCarry J
  cases J with
  | niveauOne J =>
      rcases pin.pinnedNiveauOneCarry_bound_or_exception hp3 J hJ with
        hCarry | hExceptional
      · exact pin.pairedCarry_sign_of_base_negative hEmpty (.niveauOne J) hJ i
          (hCarry i) (hBaseAt i) hNegative
      · exact False.elim (hNotExceptional hExceptional)
  | niveauTwo J hComplementary =>
      have hCarry :=
        pin.pinnedNiveauTwoCarry_abs_le_two hp3 J hComplementary hJ
      exact pin.pairedCarry_sign_of_base_negative hEmpty
        (.niveauTwo J hComplementary) hJ i (hCarry i) (hBaseAt i) hNegative

/-- For the niveau-one profile of strictly interior coordinates, a negative
empty-profile carry excludes the adjacent coordinate pair `(1, p)`. -/
-- KLSposet.Pinning.interiorProfile_negative_excludes_one_p formalizes \label{lem:I-profile} in poset.tex.
theorem interiorProfile_negative_excludes_one_p
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hInterior : Profile.niveauOne
      {k : ZMod f | 0 < sigma.u k ∧ sigma.u k < p} ∈
        compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod f) (hNegative : pin.pinnedNiveauOneCarry ∅ hEmpty i < 0) :
    (sigma.u i, sigma.u (i + 1)) ≠ (1, p) := by
  by_cases hExceptionalPair : ExceptionalCarryPair sigma sigma'
  · intro hPair
    have hui : sigma.u i = 1 := congrArg Prod.fst hPair
    have huiThree : sigma.u i = 3 := hExceptionalPair.2.1 i
    omega
  intro hPair
  have hui : sigma.u i = 1 := congrArg Prod.fst hPair
  have huiNext : sigma.u (i + 1) = p := congrArg Prod.snd hPair
  let J : Set (ZMod f) := {k | 0 < sigma.u k ∧ sigma.u k < p}
  change Profile.niveauOne J ∈
    compatibleProfiles hp hf chars sigma sigma' at hInterior
  have hiJ : i ∈ J := by
    simp only [J, Set.mem_setOf_eq]
    omega
  have hiNextNotJ : i + 1 ∉ J := by
    simp only [J, Set.mem_setOf_eq]
    omega
  have hBaseCarry : ∀ k, |pin.pinnedNiveauOneCarry ∅ hEmpty k| ≤ 2 := by
    rcases pin.pinnedNiveauOneCarry_bound_or_exception hp3 ∅ hEmpty with
      hBound | hExceptional
    · exact hBound
    · exact False.elim (hExceptionalPair hExceptional)
  have hInteriorCarry :
      ∀ k, |pin.pinnedNiveauOneCarry J hInterior k| ≤ 2 := by
    rcases pin.pinnedNiveauOneCarry_bound_or_exception hp3 J hInterior with
      hBound | hExceptional
    · exact hBound
    · exact False.elim (hExceptionalPair hExceptional)
  have hBaseAt :=
    pin.baseCarryAt_abs_le_two hEmpty hBaseCarry (.niveauOne J)
  have hSumBound := pin.pairedCarrySum_abs_le_two hEmpty (.niveauOne J)
    hInterior hInteriorCarry hBaseAt
  have hDifferenceBound :=
    pin.pairedCarryDifference_abs_le_two hEmpty (.niveauOne J) hInterior
      hInteriorCarry hBaseAt
  have hNegativeAt : pin.baseCarryAt hEmpty (.niveauOne J) i < 0 := by
    simpa only [baseCarryAt] using hNegative
  have hSigns := pin.pairedCarry_sign_of_base_negative_of_not_exception hp3
    hExceptionalPair hEmpty (.niveauOne J) hInterior i hNegativeAt
  have hSumAtZero :
      pin.pairedCarrySum hEmpty (.niveauOne J) hInterior i = 0 := by
    rcases (pin.niveauOnePairedCarryAlternative_normalized hEmpty J hInterior i).1
        hiJ with hSumRecurrence | hDifferenceEquation
    · exact (boundedHomogeneousPair_eq_zero hp3
        (hSumBound (i - 1)) (hSumBound i) hSumRecurrence).2
    · let dPrev :=
        pin.pairedCarryDifference hEmpty (.niveauOne J) hInterior (i - 1)
      let dAt := pin.pairedCarryDifference hEmpty (.niveauOne J) hInterior i
      have hEquation : (1 : Int) = (p : Int) * dPrev - dAt := by
        simpa only [hui, Nat.cast_one, dPrev, dAt] using hDifferenceEquation
      have hPrevBound : |dPrev| ≤ 2 := by
        simpa only [dPrev] using hDifferenceBound (i - 1)
      have hAtBound : |dAt| ≤ 2 := by
        simpa only [dAt] using hDifferenceBound i
      rcases abs_le.mp hPrevBound with ⟨hPrevLower, hPrevUpper⟩
      rcases abs_le.mp hAtBound with ⟨hAtLower, hAtUpper⟩
      have hAtNonnegative : 0 ≤ dAt := hSigns.2
      have hDifferenceAt : dAt = 2 := by
        interval_cases dPrev <;> omega
      have hSumDouble :=
        pin.two_mul_pairedCarrySum hEmpty (.niveauOne J) hInterior i
      have hDifferenceDouble :=
        pin.two_mul_pairedCarryDifference hEmpty (.niveauOne J) hInterior i
      have hBaseLower := (abs_le.mp (hBaseAt i)).1
      dsimp only [dAt] at hDifferenceAt
      omega
  rcases
      (pin.niveauOnePairedCarryAlternative_normalized hEmpty J hInterior
        (i + 1)).2 hiNextNotJ with hSumEquation | hDifferenceRecurrence
  · have hSumNextBounds := abs_le.mp (hSumBound (i + 1))
    simp only [huiNext, add_sub_cancel_right, hSumAtZero] at hSumEquation
    omega
  · have hDifferenceRecurrence' :
        (p : Int) *
            pin.pairedCarryDifference hEmpty (.niveauOne J) hInterior i =
          pin.pairedCarryDifference hEmpty (.niveauOne J) hInterior (i + 1) := by
      simpa only [add_sub_cancel_right] using hDifferenceRecurrence
    have hDifferenceZero := boundedHomogeneousPair_eq_zero hp3
      (hDifferenceBound i) (hDifferenceBound (i + 1))
      hDifferenceRecurrence'
    have hSumDouble :=
      pin.two_mul_pairedCarrySum hEmpty (.niveauOne J) hInterior i
    have hDifferenceDouble :=
      pin.two_mul_pairedCarryDifference hEmpty (.niveauOne J) hInterior i
    omega

/-- On the prescribed first half of the niveau-two profile in
`lem:P-profile`, a zero paired sum propagates one step backwards. -/
theorem prescribedNiveauTwo_sum_zero_propagates_backward
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (P : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ P ↔ i + f ∉ P)
    (hP : Profile.niveauTwo P hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod (2 * f))
    (hPrescribed : i ∈ P ↔ sigma.periodicU hf i = p)
    (hNegative : pin.baseCarryAt hEmpty (.niveauTwo P hComplementary) i < 0)
    (hSumZero :
      pin.pairedCarrySum hEmpty (.niveauTwo P hComplementary) hP i = 0) :
    pin.pairedCarrySum hEmpty (.niveauTwo P hComplementary) hP (i - 1) = 0 := by
  rcases pin.pairedCarry_bounds_or_exception hp3 hEmpty
      (.niveauTwo P hComplementary) hP with hBounds | hExceptional
  · let sPrev :=
      pin.pairedCarrySum hEmpty (.niveauTwo P hComplementary) hP (i - 1)
    let dPrev :=
      pin.pairedCarryDifference hEmpty (.niveauTwo P hComplementary) hP (i - 1)
    let dAt := pin.pairedCarryDifference hEmpty (.niveauTwo P hComplementary) hP i
    by_cases hiP : i ∈ P
    · rcases
          (pin.niveauTwoPairedCarryAlternative_normalized hEmpty P
            hComplementary hP i).1 hiP with hSumRecurrence | hDifferenceEquation
      · have hRecurrence : (p : Int) * sPrev = 0 := by
          simpa only [sPrev, hSumZero] using hSumRecurrence
        have hpNe : (p : Int) ≠ 0 := by omega
        have hSumPrev : sPrev = 0 :=
          (mul_eq_zero.mp hRecurrence).resolve_left hpNe
        simpa only [sPrev] using hSumPrev
      · have hui : sigma.periodicU hf i = p := hPrescribed.mp hiP
        have hEquation : (p : Int) = (p : Int) * dPrev - dAt := by
          simpa only [hui, Nat.cast_ofNat, dPrev, dAt] using hDifferenceEquation
        have hPrevBound : |dPrev| ≤ 2 := by
          simpa only [dPrev] using hBounds.2 (i - 1)
        have hAtBound : |dAt| ≤ 2 := by
          simpa only [dAt] using hBounds.2 i
        rcases abs_le.mp hPrevBound with ⟨hPrevLower, hPrevUpper⟩
        rcases abs_le.mp hAtBound with ⟨hAtLower, hAtUpper⟩
        have hDifferenceAt : dAt = 0 := by
          interval_cases dPrev <;> interval_cases dAt <;> omega
        have hSumDouble := pin.two_mul_pairedCarrySum hEmpty
          (.niveauTwo P hComplementary) hP i
        have hDifferenceDouble := pin.two_mul_pairedCarryDifference hEmpty
          (.niveauTwo P hComplementary) hP i
        dsimp only [dAt] at hDifferenceAt
        omega
    · have huiNe : sigma.periodicU hf i ≠ p := by
        exact fun hui => hiP (hPrescribed.mpr hui)
      rcases
          (pin.niveauTwoPairedCarryAlternative_normalized hEmpty P
            hComplementary hP i).2 hiP with hSumEquation | hDifferenceRecurrence
      · have huBound : sigma.periodicU hf i ≤ p :=
          sigma.u_le (periodicIndex hf i)
        have hPrevBound : |sPrev| ≤ 2 := by
          simpa only [sPrev] using hBounds.1 (i - 1)
        rcases abs_le.mp hPrevBound with ⟨hPrevLower, hPrevUpper⟩
        have hSumEquation' :
            -(sigma.periodicU hf i : Int) = (p : Int) * sPrev := by
          simpa only [sPrev, hSumZero, sub_zero] using hSumEquation
        have hSumPrev : sPrev = 0 := by
          interval_cases sPrev <;> omega
        simpa only [sPrev] using hSumPrev
      · have hDifferenceZero := boundedHomogeneousPair_eq_zero hp3
          (hBounds.2 (i - 1)) (hBounds.2 i) hDifferenceRecurrence
        have hSumDouble := pin.two_mul_pairedCarrySum hEmpty
          (.niveauTwo P hComplementary) hP i
        have hDifferenceDouble := pin.two_mul_pairedCarryDifference hEmpty
          (.niveauTwo P hComplementary) hP i
        omega
  · exact False.elim (hNotExceptional hExceptional)

/-- On the prescribed first half of the niveau-two profile in
`lem:P-profile`, a zero paired sum propagates forwards across a coordinate
different from `p`, and that coordinate is zero. -/
theorem prescribedNiveauTwo_sum_zero_propagates_forward
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (P : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ P ↔ i + f ∉ P)
    (hP : Profile.niveauTwo P hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod (2 * f))
    (hPrescribed : i ∈ P ↔ sigma.periodicU hf i = p)
    (huiNe : sigma.periodicU hf i ≠ p)
    (hNegative : pin.baseCarryAt hEmpty (.niveauTwo P hComplementary) i < 0)
    (hNegativePrev :
      pin.baseCarryAt hEmpty (.niveauTwo P hComplementary) (i - 1) < 0)
    (hSumPrevZero :
      pin.pairedCarrySum hEmpty (.niveauTwo P hComplementary) hP (i - 1) = 0) :
    pin.pairedCarrySum hEmpty (.niveauTwo P hComplementary) hP i = 0 ∧
      sigma.periodicU hf i = 0 := by
  have hiP : i ∉ P := fun hi => huiNe (hPrescribed.mp hi)
  rcases pin.pairedCarry_bounds_or_exception hp3 hEmpty
      (.niveauTwo P hComplementary) hP with hBounds | hExceptional
  · rcases
        (pin.niveauTwoPairedCarryAlternative_normalized hEmpty P
          hComplementary hP i).2 hiP with hSumEquation | hDifferenceRecurrence
    · have hSigns := pin.pairedCarry_sign_of_base_negative_of_not_exception hp3
        hNotExceptional hEmpty (.niveauTwo P hComplementary) hP i hNegative
      have hSumEquation' :
          -(sigma.periodicU hf i : Int) =
            -pin.pairedCarrySum hEmpty (.niveauTwo P hComplementary) hP i := by
        simpa only [hSumPrevZero, mul_zero, zero_sub] using hSumEquation
      constructor <;> omega
    · have hDifferenceZero := boundedHomogeneousPair_eq_zero hp3
        (hBounds.2 (i - 1)) (hBounds.2 i) hDifferenceRecurrence
      have hSumDouble := pin.two_mul_pairedCarrySum hEmpty
        (.niveauTwo P hComplementary) hP (i - 1)
      have hDifferenceDouble := pin.two_mul_pairedCarryDifference hEmpty
        (.niveauTwo P hComplementary) hP (i - 1)
      omega
  · exact False.elim (hNotExceptional hExceptional)

/-- Iterating the backward propagation step on the prescribed first half
takes a zero paired sum at any first-half index back to index zero. -/
theorem prescribedNiveauTwo_sum_zero_propagates_backward_to_zero
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (P : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ P ↔ i + f ∉ P)
    (hP : Profile.niveauTwo P hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hPrescribed : ∀ k : Nat, k < f →
      ((k : ZMod (2 * f)) ∈ P ↔
        sigma.periodicU hf (k : ZMod (2 * f)) = p))
    (hNegative : ∀ i : ZMod (2 * f),
      pin.baseCarryAt hEmpty (.niveauTwo P hComplementary) i < 0)
    (n : Nat) (hn : n < f)
    (hSumZero : pin.pairedCarrySum hEmpty (.niveauTwo P hComplementary) hP
      (n : ZMod (2 * f)) = 0) :
    pin.pairedCarrySum hEmpty (.niveauTwo P hComplementary) hP
      (0 : ZMod (2 * f)) = 0 := by
  revert hn hSumZero
  induction n with
  | zero =>
      intro _ hSumZero
      simpa only [Nat.cast_zero] using hSumZero
  | succ n ih =>
      intro hn hSumZero
      have hnlt : n < f := by omega
      let i : ZMod (2 * f) := (n + 1 : Nat)
      have hIndex :
          i - 1 = (n : ZMod (2 * f)) := by
        simp only [i, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      have hStep :
          pin.pairedCarrySum hEmpty (.niveauTwo P hComplementary) hP
              (i - 1) = 0 :=
        pin.prescribedNiveauTwo_sum_zero_propagates_backward hp3
          hNotExceptional hEmpty P hComplementary hP i
          (by simpa only [i] using hPrescribed (n + 1) hn)
          (hNegative i) (by simpa only [i] using hSumZero)
      rw [hIndex] at hStep
      exact ih hnlt hStep

/-- Iterating the forward propagation step on the prescribed first half
preserves the zero paired sum and proves that every crossed source coordinate
is zero. -/
theorem prescribedNiveauTwo_sum_zero_propagates_forward_firstHalf
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (P : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ P ↔ i + f ∉ P)
    (hP : Profile.niveauTwo P hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hPrescribed : ∀ k : Nat, k < f →
      ((k : ZMod (2 * f)) ∈ P ↔
        sigma.periodicU hf (k : ZMod (2 * f)) = p))
    (hNegative : ∀ i : ZMod (2 * f),
      pin.baseCarryAt hEmpty (.niveauTwo P hComplementary) i < 0)
    (hNoZeroP : ∀ k : Nat, k + 1 < f →
      ¬ (sigma.periodicU hf (k : ZMod (2 * f)) = 0 ∧
        sigma.periodicU hf ((k + 1 : Nat) : ZMod (2 * f)) = p))
    (hZero : sigma.u 0 = 0)
    (hSumZero : pin.pairedCarrySum hEmpty (.niveauTwo P hComplementary) hP
      (0 : ZMod (2 * f)) = 0)
    (n : Nat) (hn : n < f) :
    pin.pairedCarrySum hEmpty (.niveauTwo P hComplementary) hP
        (n : ZMod (2 * f)) = 0 ∧
      sigma.periodicU hf (n : ZMod (2 * f)) = 0 := by
  induction n with
  | zero =>
      constructor
      · simpa only [Nat.cast_zero] using hSumZero
      · simp [PhantomWeight.periodicU, periodicIndex, hZero]
  | succ n ih =>
      have hnlt : n < f := by omega
      rcases ih hnlt with ⟨hSumPrevZero, huPrevZero⟩
      have huAtNe :
          sigma.periodicU hf ((n + 1 : Nat) : ZMod (2 * f)) ≠ p := by
        intro huAt
        apply hNoZeroP n hn
        exact ⟨huPrevZero, huAt⟩
      let i : ZMod (2 * f) := (n + 1 : Nat)
      have hIndex :
          i - 1 = (n : ZMod (2 * f)) := by
        simp only [i, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      have hStep := pin.prescribedNiveauTwo_sum_zero_propagates_forward hp3
        hNotExceptional hEmpty P hComplementary hP i
        (by simpa only [i] using hPrescribed (n + 1) hn)
        (by simpa only [i] using huAtNe) (hNegative i) (hNegative (i - 1)) (by
          rw [hIndex]
          exact hSumPrevZero)
      simpa only [i] using hStep

/-- If a source coordinate vanishes and the empty-profile carry is negative
there and at its predecessor, then the predecessor carry is `-1`. -/
theorem emptyCarry_predecessor_eq_neg_one_of_zero_coordinate_at
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod f) (hZero : sigma.u i = 0)
    (hNegativeAt : pin.pinnedNiveauOneCarry ∅ hEmpty i < 0)
    (hNegativePrev : pin.pinnedNiveauOneCarry ∅ hEmpty (i - 1) < 0) :
    pin.pinnedNiveauOneCarry ∅ hEmpty (i - 1) = -1 := by
  have hCarryBound : ∀ j, |pin.pinnedNiveauOneCarry ∅ hEmpty j| ≤ 2 := by
    rcases pin.pinnedNiveauOneCarry_bound_or_exception hp3 ∅ hEmpty with
      hBound | hExceptional
    · exact hBound
    · exact False.elim (hNotExceptional hExceptional)
  let xPrev := pin.pinnedNiveauOneCarry ∅ hEmpty (i - 1)
  let xAt := pin.pinnedNiveauOneCarry ∅ hEmpty i
  let y := niveauOneCarryInput sigma sigma' ∅
    (pin.niveauOneTarget ∅ hEmpty) i
  have hEquation : y = (p : Int) * xPrev - xAt := by
    simpa only [y, xPrev, xAt] using pin.pinnedNiveauOneCarry_spec ∅ hEmpty i
  have hInputBound : |y| ≤ (p : Int) := by
    have hu' : (sigma'.u i : Int) ≤ (p : Int) := by
      exact_mod_cast sigma'.u_le i
    have hu'Nonnegative : (0 : Int) ≤ sigma'.u i := by omega
    dsimp only [y, niveauOneCarryInput]
    rw [hZero]
    simp only [Nat.cast_zero, mul_zero, sub_zero, abs_mul,
      Profile.abs_sign, one_mul, abs_of_nonneg hu'Nonnegative]
    exact hu'
  have hPrevBound : |xPrev| ≤ 2 := by
    simpa only [xPrev] using hCarryBound (i - 1)
  have hAtBound : |xAt| ≤ 2 := by
    simpa only [xAt] using hCarryBound i
  rcases abs_le.mp hPrevBound with ⟨hPrevLower, hPrevUpper⟩
  rcases abs_le.mp hAtBound with ⟨hAtLower, hAtUpper⟩
  rcases abs_le.mp hInputBound with ⟨hInputLower, hInputUpper⟩
  have hPrevNegative : xPrev < 0 := by
    simpa only [xPrev] using hNegativePrev
  have hAtNegative : xAt < 0 := by
    simpa only [xAt] using hNegativeAt
  have hxPrev : xPrev = -1 := by
    interval_cases xPrev <;> interval_cases xAt <;> omega
  simpa only [xPrev] using hxPrev

/-- If the source coordinate at zero vanishes and the empty-profile carry is
negative at zero and its predecessor, then the predecessor carry is `-1`.
This is the carry bound used in the boundary paragraph of `lem:P-profile`. -/
theorem emptyCarry_predecessor_eq_neg_one_of_zero_coordinate
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hZero : sigma.u 0 = 0)
    (hNegativeZero : pin.pinnedNiveauOneCarry ∅ hEmpty 0 < 0)
    (hNegativePrev : pin.pinnedNiveauOneCarry ∅ hEmpty (0 - 1) < 0) :
    pin.pinnedNiveauOneCarry ∅ hEmpty (0 - 1) = -1 := by
  have hCarryBound : ∀ i, |pin.pinnedNiveauOneCarry ∅ hEmpty i| ≤ 2 := by
    rcases pin.pinnedNiveauOneCarry_bound_or_exception hp3 ∅ hEmpty with
      hBound | hExceptional
    · exact hBound
    · exact False.elim (hNotExceptional hExceptional)
  let xPrev := pin.pinnedNiveauOneCarry ∅ hEmpty (0 - 1)
  let xZero := pin.pinnedNiveauOneCarry ∅ hEmpty 0
  let y := niveauOneCarryInput sigma sigma' ∅ (pin.niveauOneTarget ∅ hEmpty) 0
  have hEquation : y = (p : Int) * xPrev - xZero := by
    simpa only [y, xPrev, xZero] using pin.pinnedNiveauOneCarry_spec ∅ hEmpty 0
  have hInputBound : |y| ≤ (p : Int) := by
    have hu' : (sigma'.u 0 : Int) ≤ (p : Int) := by
      exact_mod_cast sigma'.u_le 0
    have hu'Nonnegative : (0 : Int) ≤ sigma'.u 0 := by omega
    dsimp only [y, niveauOneCarryInput]
    rw [hZero]
    simp only [Nat.cast_zero, mul_zero, sub_zero, abs_mul,
      Profile.abs_sign, one_mul, abs_of_nonneg hu'Nonnegative]
    exact hu'
  have hPrevBound : |xPrev| ≤ 2 := by
    simpa only [xPrev] using hCarryBound (0 - 1)
  have hZeroBound : |xZero| ≤ 2 := by
    simpa only [xZero] using hCarryBound 0
  rcases abs_le.mp hPrevBound with ⟨hPrevLower, hPrevUpper⟩
  rcases abs_le.mp hZeroBound with ⟨hZeroLower, hZeroUpper⟩
  rcases abs_le.mp hInputBound with ⟨hInputLower, hInputUpper⟩
  have hPrevNegative : xPrev < 0 := by simpa only [xPrev] using hNegativePrev
  have hZeroNegative : xZero < 0 := by simpa only [xZero] using hNegativeZero
  have hxPrev : xPrev = -1 := by
    interval_cases xPrev <;> interval_cases xZero <;> omega
  simpa only [xPrev] using hxPrev

/-- At any zero source coordinate of a prescribed niveau-two profile, the
normalized alternative makes either the paired sums or the paired differences
vanish there and at its predecessor. -/
theorem prescribedNiveauTwo_zero_boundary_alternative_at
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (P : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ P ↔ i + f ∉ P)
    (hP : Profile.niveauTwo P hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (a : ZMod (2 * f))
    (hPrescribedAt : a ∈ P ↔ sigma.periodicU hf a = p)
    (hZero : sigma.periodicU hf a = 0) :
    (pin.pairedCarrySum hEmpty (.niveauTwo P hComplementary) hP (a - 1) = 0 ∧
        pin.pairedCarrySum hEmpty (.niveauTwo P hComplementary) hP a = 0) ∨
      (pin.pairedCarryDifference hEmpty (.niveauTwo P hComplementary) hP
            (a - 1) = 0 ∧
        pin.pairedCarryDifference hEmpty (.niveauTwo P hComplementary) hP a = 0) := by
  have hAtNotP : a ∉ P := by
    exact fun hmem ↦ by have := hPrescribedAt.mp hmem; omega
  rcases pin.pairedCarry_bounds_or_exception hp3 hEmpty
      (.niveauTwo P hComplementary) hP with hBounds | hExceptional
  · rcases (pin.niveauTwoPairedCarryAlternative_normalized hEmpty P
        hComplementary hP a).2 hAtNotP with
      hSumRecurrence | hDifferenceRecurrence
    · left
      have hRecurrence :
          (p : Int) * pin.pairedCarrySum hEmpty
              (.niveauTwo P hComplementary) hP (a - 1) =
            pin.pairedCarrySum hEmpty (.niveauTwo P hComplementary) hP a := by
        have hZeroEquation : (0 : Int) =
            (p : Int) * pin.pairedCarrySum hEmpty
                (.niveauTwo P hComplementary) hP (a - 1) -
              pin.pairedCarrySum hEmpty (.niveauTwo P hComplementary) hP a := by
          simpa only [hZero, Nat.cast_zero, neg_zero] using hSumRecurrence
        exact sub_eq_zero.mp hZeroEquation.symm
      exact boundedHomogeneousPair_eq_zero hp3
        (hBounds.1 (a - 1)) (hBounds.1 a) hRecurrence
    · right
      exact boundedHomogeneousPair_eq_zero hp3
        (hBounds.2 (a - 1)) (hBounds.2 a) hDifferenceRecurrence
  · exact False.elim (hNotExceptional hExceptional)

/-- At the zero coordinate of the prescribed niveau-two profile, the
normalized alternative makes either the paired sums or the paired differences
vanish at zero and its predecessor. -/
theorem prescribedNiveauTwo_zero_boundary_alternative
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (P : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ P ↔ i + f ∉ P)
    (hP : Profile.niveauTwo P hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (hPrescribedZero :
      (0 : ZMod (2 * f)) ∈ P ↔ sigma.periodicU hf 0 = p)
    (hZero : sigma.u 0 = 0) :
    (pin.pairedCarrySum hEmpty (.niveauTwo P hComplementary) hP
          ((0 : ZMod (2 * f)) - 1) = 0 ∧
        pin.pairedCarrySum hEmpty (.niveauTwo P hComplementary) hP
          (0 : ZMod (2 * f)) = 0) ∨
      (pin.pairedCarryDifference hEmpty (.niveauTwo P hComplementary) hP
          ((0 : ZMod (2 * f)) - 1) = 0 ∧
        pin.pairedCarryDifference hEmpty (.niveauTwo P hComplementary) hP
          (0 : ZMod (2 * f)) = 0) := by
  have hPeriodicZero : sigma.periodicU hf (0 : ZMod (2 * f)) = 0 := by
    simp [PhantomWeight.periodicU, periodicIndex, hZero]
  have hZeroNotP : (0 : ZMod (2 * f)) ∉ P := by
    exact fun hmem => by
      have := hPrescribedZero.mp hmem
      omega
  rcases pin.pairedCarry_bounds_or_exception hp3 hEmpty
      (.niveauTwo P hComplementary) hP with hBounds | hExceptional
  · rcases
        (pin.niveauTwoPairedCarryAlternative_normalized hEmpty P
          hComplementary hP (0 : ZMod (2 * f))).2 hZeroNotP with
      hSumRecurrence | hDifferenceRecurrence
    · left
      have hSumRecurrence' :
          (p : Int) * pin.pairedCarrySum hEmpty
              (.niveauTwo P hComplementary) hP ((0 : ZMod (2 * f)) - 1) =
            pin.pairedCarrySum hEmpty (.niveauTwo P hComplementary) hP
              (0 : ZMod (2 * f)) := by
        have hZero : (0 : Int) =
            (p : Int) * pin.pairedCarrySum hEmpty
                (.niveauTwo P hComplementary) hP ((0 : ZMod (2 * f)) - 1) -
              pin.pairedCarrySum hEmpty (.niveauTwo P hComplementary) hP
                (0 : ZMod (2 * f)) := by
          simpa only [hPeriodicZero, Nat.cast_zero, neg_zero] using hSumRecurrence
        exact sub_eq_zero.mp hZero.symm
      exact boundedHomogeneousPair_eq_zero hp3
        (hBounds.1 ((0 : ZMod (2 * f)) - 1))
        (hBounds.1 (0 : ZMod (2 * f))) hSumRecurrence'
    · right
      exact boundedHomogeneousPair_eq_zero hp3
        (hBounds.2 ((0 : ZMod (2 * f)) - 1))
        (hBounds.2 (0 : ZMod (2 * f))) hDifferenceRecurrence
  · exact False.elim (hNotExceptional hExceptional)

/-- If the periodically interpreted empty carry is `-1` at an index, then a
bounded same-niveau carry of the same parity is `-1` or `1`. -/
theorem pinnedNiveauTwoCarry_eq_neg_one_or_one_of_base_eq_neg_one
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (P : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ P ↔ i + f ∉ P)
    (hP : Profile.niveauTwo P hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod (2 * f))
    (hBase : pin.baseCarryAt hEmpty (.niveauTwo P hComplementary) i = -1) :
    pin.sameNiveauCarry (.niveauTwo P hComplementary) hP i = -1 ∨
      pin.sameNiveauCarry (.niveauTwo P hComplementary) hP i = 1 := by
  let xP := pin.sameNiveauCarry (.niveauTwo P hComplementary) hP i
  have hBound : |xP| ≤ 2 := by
    simpa only [sameNiveauCarry, xP] using
      pin.pinnedNiveauTwoCarry_abs_le_two hp3 P hComplementary hP i
  rcases abs_le.mp hBound with ⟨hLower, hUpper⟩
  rcases pin.pairedCarry_difference_even hEmpty
      (.niveauTwo P hComplementary) hP i with ⟨k, hk⟩
  have hParity : xP - (-1) = k + k := by
    simpa only [xP, hBase] using hk
  interval_cases xP <;> omega

/-- The prescribed niveau-two profile in `lem:P-profile` cannot be compatible
when all empty-profile carries are negative, the zeroth coordinate vanishes,
and no zero coordinate is followed cyclically by `p`. -/
-- KLSposet.Pinning.prescribedNiveauTwo_not_compatible formalizes \label{lem:P-profile} in poset.tex.
theorem prescribedNiveauTwo_not_compatible
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (P : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ P ↔ i + f ∉ P)
    (hPrescribed : ∀ k : Nat, k < f →
      ((k : ZMod (2 * f)) ∈ P ↔
        sigma.periodicU hf (k : ZMod (2 * f)) = p))
    (hZero : sigma.u 0 = 0)
    (hNoZeroP : ∀ i : ZMod f,
      (sigma.u (i - 1), sigma.u i) ≠ (0, p))
    (hNegative : ∀ i : ZMod f,
      pin.pinnedNiveauOneCarry ∅ hEmpty i < 0) :
    Profile.niveauTwo P hComplementary ∉
      compatibleProfiles hp hf chars sigma sigma' := by
  intro hP
  have hNotExceptional : ¬ ExceptionalCarryPair sigma sigma' := by
    intro hExceptional
    have huThree := hExceptional.2.1 0
    omega
  let J : Profile f := .niveauTwo P hComplementary
  let prev : ZMod (2 * f) := 0 - 1
  let last : ZMod (2 * f) := (f - 1 : Nat)
  have hNegativeDoubled : ∀ i : ZMod (2 * f),
      pin.baseCarryAt hEmpty J i < 0 := by
    intro i
    simpa only [J, baseCarryAt] using hNegative (periodicIndex hf i)
  have hBasePrevOriginal :
      pin.pinnedNiveauOneCarry ∅ hEmpty ((0 : ZMod f) - 1) = -1 :=
    pin.emptyCarry_predecessor_eq_neg_one_of_zero_coordinate hp3
      hNotExceptional hEmpty hZero (hNegative 0) (hNegative (0 - 1))
  have hPeriodicPrev : periodicIndex hf prev = (0 : ZMod f) - 1 := by
    dsimp only [prev]
    rw [periodicIndex_sub_one]
    rw [periodicIndex_eq_castHom]
    simp
  have hBasePrev : pin.baseCarryAt hEmpty J prev = -1 := by
    simp only [J, baseCarryAt, hPeriodicPrev]
    exact hBasePrevOriginal
  have hLastCast :
      ((f - 1 : Nat) : ZMod (2 * f)) = (f : ZMod (2 * f)) - 1 := by
    have hfSplit : f = (f - 1) + 1 := by omega
    have hCast := congrArg (fun n : Nat ↦ (n : ZMod (2 * f))) hfSplit
    simp only [Nat.cast_add, Nat.cast_one] at hCast
    rw [hCast]
    ring
  have hLastAddHalf : last + f = prev := by
    dsimp only [last, prev]
    rw [hLastCast]
    calc
      (f : ZMod (2 * f)) - 1 + f =
          ((2 * f : Nat) : ZMod (2 * f)) - 1 := by
            push_cast
            ring
      _ = 0 - 1 := by rw [ZMod.natCast_self]
  have hPeriodicLast : periodicIndex hf last = periodicIndex hf prev := by
    rw [← periodicIndex_add_half hf last, hLastAddHalf]
  have hBaseLast : pin.baseCarryAt hEmpty J last = -1 := by
    simpa only [J, baseCarryAt, hPeriodicLast] using hBasePrev
  have hAntiPeriodic : ∀ i : ZMod (2 * f),
      pin.sameNiveauCarry J hP (i + (f : ZMod (2 * f))) =
        -pin.sameNiveauCarry J hP i := by
    intro i
    simpa only [J, sameNiveauCarry] using
      (niveauTwoCarryEquation_antiPeriodic hp hf sigma sigma' P
        (pin.niveauTwoTarget P hComplementary hP) hComplementary
        (pin.niveauTwoTarget_complementary P hComplementary hP)
        (pin.pinnedNiveauTwoCarry_spec P hComplementary hP) i)
  have hAntiLast :
      pin.sameNiveauCarry J hP prev =
        -pin.sameNiveauCarry J hP last := by
    simpa only [hLastAddHalf] using hAntiPeriodic last
  have hPinnedPrev : pin.sameNiveauCarry J hP prev = -1 ∨
      pin.sameNiveauCarry J hP prev = 1 := by
    simpa only [J, sameNiveauCarry] using
      (pin.pinnedNiveauTwoCarry_eq_neg_one_or_one_of_base_eq_neg_one hp3
        hEmpty P hComplementary hP prev (by simpa only [J] using hBasePrev))
  have hPinnedPrevNe : pin.sameNiveauCarry J hP prev ≠ 0 := by
    rcases hPinnedPrev with hPinnedPrev | hPinnedPrev <;> omega
  have hNoZeroPFirstHalf : ∀ k : Nat, k + 1 < f →
      ¬ (sigma.periodicU hf (k : ZMod (2 * f)) = 0 ∧
        sigma.periodicU hf ((k + 1 : Nat) : ZMod (2 * f)) = p) := by
    intro k hk hPair
    have hklt : k < f := by omega
    have hPrevIndex :
        sigma.periodicU hf (k : ZMod (2 * f)) = sigma.u (k : ZMod f) := by
      rw [PhantomWeight.periodicU, periodicIndex_natCast hf k hklt]
    have hAtIndex :
        sigma.periodicU hf ((k + 1 : Nat) : ZMod (2 * f)) =
          sigma.u ((k + 1 : Nat) : ZMod f) := by
      rw [PhantomWeight.periodicU, periodicIndex_natCast hf (k + 1) hk]
    have hIndex :
        ((k + 1 : Nat) : ZMod f) - 1 = (k : ZMod f) := by
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    apply hNoZeroP ((k + 1 : Nat) : ZMod f)
    rw [hIndex]
    exact Prod.ext (by simpa only [← hPrevIndex] using hPair.1)
      (by simpa only [← hAtIndex] using hPair.2)
  have hBoundary := pin.prescribedNiveauTwo_zero_boundary_alternative hp3
    hNotExceptional hEmpty P hComplementary hP
    (by simpa only [Nat.cast_zero] using hPrescribed 0 (by omega)) hZero
  rcases hBoundary with hSumBoundary | hDifferenceBoundary
  · have hForward :=
      pin.prescribedNiveauTwo_sum_zero_propagates_forward_firstHalf hp3
        hNotExceptional hEmpty P hComplementary hP hPrescribed
        (by simpa only [J] using hNegativeDoubled) hNoZeroPFirstHalf hZero
        (by simpa only [J] using hSumBoundary.2) (f - 1) (by omega)
    have hSumLast : pin.pairedCarrySum hEmpty J hP last = 0 := by
      simpa only [J, last] using hForward.1
    have hSumPrev : pin.pairedCarrySum hEmpty J hP prev = 0 := by
      simpa only [J, prev] using hSumBoundary.1
    have hSumPrevDouble := pin.two_mul_pairedCarrySum hEmpty J hP prev
    have hSumLastDouble := pin.two_mul_pairedCarrySum hEmpty J hP last
    have hPinnedPrevEq : pin.sameNiveauCarry J hP prev = 1 := by
      omega
    have hPinnedLastEq : pin.sameNiveauCarry J hP last = 1 := by
      omega
    omega
  · have hDifferencePrevDouble :=
      pin.two_mul_pairedCarryDifference hEmpty J hP prev
    have hDifferencePrev :
        pin.pairedCarryDifference hEmpty J hP prev = 0 := by
      simpa only [J, prev] using hDifferenceBoundary.1
    have hPinnedPrevEq : pin.sameNiveauCarry J hP prev = -1 := by
      omega
    have hPinnedLastEq : pin.sameNiveauCarry J hP last = 1 := by
      omega
    have hSumLastDouble := pin.two_mul_pairedCarrySum hEmpty J hP last
    have hSumLast : pin.pairedCarrySum hEmpty J hP last = 0 := by
      omega
    have hBackward :=
      pin.prescribedNiveauTwo_sum_zero_propagates_backward_to_zero hp3
        hNotExceptional hEmpty P hComplementary hP hPrescribed
        (by simpa only [J] using hNegativeDoubled) (f - 1) (by omega)
        (by simpa only [J, last] using hSumLast)
    have hSumZero :
        pin.pairedCarrySum hEmpty J hP (0 : ZMod (2 * f)) = 0 := by
      simpa only [J] using hBackward
    have hDifferenceZero :
        pin.pairedCarryDifference hEmpty J hP (0 : ZMod (2 * f)) = 0 := by
      simpa only [J] using hDifferenceBoundary.2
    have hSumZeroDouble :=
      pin.two_mul_pairedCarrySum hEmpty J hP (0 : ZMod (2 * f))
    have hDifferenceZeroDouble :=
      pin.two_mul_pairedCarryDifference hEmpty J hP (0 : ZMod (2 * f))
    have hNegativeZero := hNegativeDoubled (0 : ZMod (2 * f))
    omega

/-- The prescribed niveau-two profile cannot be compatible when its chosen
first half begins at an arbitrary zero source coordinate, all empty carries
are negative, and no cyclic zero coordinate is followed by `p`. -/
theorem prescribedNiveauTwo_not_compatible_at
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (P : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ P ↔ i + f ∉ P)
    (a : ZMod (2 * f))
    (hPrescribed : ∀ k : Nat, k < f →
      (a + (k : Nat) ∈ P ↔ sigma.periodicU hf (a + (k : Nat)) = p))
    (hZero : sigma.periodicU hf a = 0)
    (hNoZeroP : ∀ i : ZMod f,
      (sigma.u (i - 1), sigma.u i) ≠ (0, p))
    (hNegative : ∀ i : ZMod f,
      pin.pinnedNiveauOneCarry ∅ hEmpty i < 0) :
    Profile.niveauTwo P hComplementary ∉
      compatibleProfiles hp hf chars sigma sigma' := by
  intro hP
  have hNotExceptional : ¬ ExceptionalCarryPair sigma sigma' := by
    intro hExceptional
    have huThree := hExceptional.2.1 (periodicIndex hf a)
    have hZeroOriginal : sigma.u (periodicIndex hf a) = 0 := by
      simpa only [PhantomWeight.periodicU] using hZero
    omega
  let J : Profile f := .niveauTwo P hComplementary
  let prev : ZMod (2 * f) := a - 1
  let last : ZMod (2 * f) := a + (f - 1 : Nat)
  have hNegativeDoubled : ∀ i : ZMod (2 * f),
      pin.baseCarryAt hEmpty J i < 0 := by
    intro i
    simpa only [J, baseCarryAt] using hNegative (periodicIndex hf i)
  have hZeroOriginal : sigma.u (periodicIndex hf a) = 0 := by
    simpa only [PhantomWeight.periodicU] using hZero
  have hBasePrevOriginal :
      pin.pinnedNiveauOneCarry ∅ hEmpty (periodicIndex hf a - 1) = -1 :=
    pin.emptyCarry_predecessor_eq_neg_one_of_zero_coordinate_at hp3
      hNotExceptional hEmpty (periodicIndex hf a) hZeroOriginal
      (hNegative (periodicIndex hf a)) (hNegative (periodicIndex hf a - 1))
  have hPeriodicPrev : periodicIndex hf prev = periodicIndex hf a - 1 := by
    dsimp only [prev]
    exact periodicIndex_sub_one hf a
  have hBasePrev : pin.baseCarryAt hEmpty J prev = -1 := by
    simp only [J, baseCarryAt, hPeriodicPrev]
    exact hBasePrevOriginal
  have hLastAddHalf : last + f = prev := by
    dsimp only [last, prev]
    have hfSplit : f = (f - 1) + 1 := by omega
    have hCast := congrArg (fun n : Nat ↦ (n : ZMod (2 * f))) hfSplit
    simp only [Nat.cast_add, Nat.cast_one] at hCast
    calc
      a + ((f - 1 : Nat) : ZMod (2 * f)) + f =
          a + ((2 * f : Nat) : ZMod (2 * f)) - 1 := by
            push_cast
            rw [hCast]
            ring
      _ = a - 1 := by rw [ZMod.natCast_self, add_zero]
  have hPeriodicLast : periodicIndex hf last = periodicIndex hf prev := by
    rw [← periodicIndex_add_half hf last, hLastAddHalf]
  have hBaseLast : pin.baseCarryAt hEmpty J last = -1 := by
    simpa only [J, baseCarryAt, hPeriodicLast] using hBasePrev
  have hAntiPeriodic : ∀ i : ZMod (2 * f),
      pin.sameNiveauCarry J hP (i + (f : ZMod (2 * f))) =
        -pin.sameNiveauCarry J hP i := by
    intro i
    simpa only [J, sameNiveauCarry] using
      (niveauTwoCarryEquation_antiPeriodic hp hf sigma sigma' P
        (pin.niveauTwoTarget P hComplementary hP) hComplementary
        (pin.niveauTwoTarget_complementary P hComplementary hP)
        (pin.pinnedNiveauTwoCarry_spec P hComplementary hP) i)
  have hAntiLast :
      pin.sameNiveauCarry J hP prev =
        -pin.sameNiveauCarry J hP last := by
    simpa only [hLastAddHalf] using hAntiPeriodic last
  have hPinnedPrev : pin.sameNiveauCarry J hP prev = -1 ∨
      pin.sameNiveauCarry J hP prev = 1 := by
    simpa only [J, sameNiveauCarry] using
      (pin.pinnedNiveauTwoCarry_eq_neg_one_or_one_of_base_eq_neg_one hp3
        hEmpty P hComplementary hP prev (by simpa only [J] using hBasePrev))
  have hNoZeroPFirstHalf : ∀ k : Nat, k + 1 < f →
      ¬ (sigma.periodicU hf (a + (k : Nat)) = 0 ∧
        sigma.periodicU hf (a + (k + 1 : Nat)) = p) := by
    intro k hk hPair
    let i : ZMod (2 * f) := a + (k + 1 : Nat)
    have hPred : periodicIndex hf i - 1 =
        periodicIndex hf (a + (k : Nat)) := by
      dsimp only [i]
      rw [periodicIndex_eq_castHom, periodicIndex_eq_castHom]
      simp only [map_add, map_natCast]
      push_cast
      ring
    apply hNoZeroP (periodicIndex hf i)
    rw [hPred]
    exact Prod.ext
      (by simpa only [PhantomWeight.periodicU] using hPair.1)
      (by simpa only [i, PhantomWeight.periodicU] using hPair.2)
  have hBoundary := pin.prescribedNiveauTwo_zero_boundary_alternative_at hp3
    hNotExceptional hEmpty P hComplementary hP a
    (by simpa only [Nat.cast_zero, add_zero] using hPrescribed 0 (by omega))
    hZero
  rcases hBoundary with hSumBoundary | hDifferenceBoundary
  · have hForward : ∀ n : Nat, n < f →
        pin.pairedCarrySum hEmpty J hP
            (a + ((n : Nat) : ZMod (2 * f))) = 0 ∧
          sigma.periodicU hf (a + ((n : Nat) : ZMod (2 * f))) = 0 := by
      intro n hn
      induction n with
      | zero =>
          simpa only [Nat.cast_zero, add_zero, J] using
            And.intro hSumBoundary.2 hZero
      | succ n ih =>
          have hnlt : n < f := by omega
          rcases ih hnlt with ⟨hSumPrev, huPrev⟩
          let i : ZMod (2 * f) := a + (n + 1 : Nat)
          have hPred : i - 1 = a + (n : Nat) := by
            dsimp only [i]
            push_cast
            ring
          have huAtNe : sigma.periodicU hf i ≠ p := by
            intro huAt
            exact hNoZeroPFirstHalf n hn ⟨huPrev, by simpa only [i] using huAt⟩
          have hStep := pin.prescribedNiveauTwo_sum_zero_propagates_forward hp3
            hNotExceptional hEmpty P hComplementary hP i
            (by simpa only [i] using hPrescribed (n + 1) hn) huAtNe
            (by simpa only [J] using hNegativeDoubled i)
            (by simpa only [J] using hNegativeDoubled (i - 1))
            (by rw [hPred]; simpa only [J] using hSumPrev)
          simpa only [i, J] using hStep
    have hForwardLast := hForward (f - 1) (by omega)
    have hSumLast : pin.pairedCarrySum hEmpty J hP last = 0 := by
      simpa only [last] using hForwardLast.1
    have hSumPrev : pin.pairedCarrySum hEmpty J hP prev = 0 := by
      simpa only [J, prev] using hSumBoundary.1
    have hSumPrevDouble := pin.two_mul_pairedCarrySum hEmpty J hP prev
    have hSumLastDouble := pin.two_mul_pairedCarrySum hEmpty J hP last
    have hPinnedPrevEq : pin.sameNiveauCarry J hP prev = 1 := by omega
    have hPinnedLastEq : pin.sameNiveauCarry J hP last = 1 := by omega
    omega
  · have hDifferencePrevDouble :=
      pin.two_mul_pairedCarryDifference hEmpty J hP prev
    have hDifferencePrev :
        pin.pairedCarryDifference hEmpty J hP prev = 0 := by
      simpa only [J, prev] using hDifferenceBoundary.1
    have hPinnedPrevEq : pin.sameNiveauCarry J hP prev = -1 := by omega
    have hPinnedLastEq : pin.sameNiveauCarry J hP last = 1 := by omega
    have hSumLastDouble := pin.two_mul_pairedCarrySum hEmpty J hP last
    have hSumLast : pin.pairedCarrySum hEmpty J hP last = 0 := by omega
    have hBackward : ∀ n : Nat, n < f →
        pin.pairedCarrySum hEmpty J hP
            (a + ((n : Nat) : ZMod (2 * f))) = 0 →
          pin.pairedCarrySum hEmpty J hP a = 0 := by
      intro n
      induction n with
      | zero =>
          intro _ hSum
          simpa only [Nat.cast_zero, add_zero] using hSum
      | succ n ih =>
          intro hn hSum
          have hnlt : n < f := by omega
          let i : ZMod (2 * f) := a + (n + 1 : Nat)
          have hPred : i - 1 = a + (n : Nat) := by
            dsimp only [i]
            push_cast
            ring
          have hStep := pin.prescribedNiveauTwo_sum_zero_propagates_backward
            hp3 hNotExceptional hEmpty P hComplementary hP i
            (by simpa only [i] using hPrescribed (n + 1) hn)
            (by simpa only [J] using hNegativeDoubled i)
            (by simpa only [i, J] using hSum)
          rw [hPred] at hStep
          exact ih hnlt hStep
    have hSumAt : pin.pairedCarrySum hEmpty J hP a = 0 :=
      hBackward (f - 1) (by omega) (by simpa only [last] using hSumLast)
    have hDifferenceAt :
        pin.pairedCarryDifference hEmpty J hP a = 0 := by
      simpa only [J] using hDifferenceBoundary.2
    have hSumAtDouble := pin.two_mul_pairedCarrySum hEmpty J hP a
    have hDifferenceAtDouble := pin.two_mul_pairedCarryDifference hEmpty J hP a
    have hNegativeAt := hNegativeDoubled a
    omega

/-- The four rows of the scalar-carry table used in the everywhere-negative
case of `thm:preliminaries`.  The sign is negative exactly at the endpoint
coordinate `u = p`. -/
theorem prescribedNiveauTwo_scalarCarry_table
    {p u : Nat} {yPrev y : Int} (hp3 : 3 ≤ p) (huLe : u ≤ p)
    (hEquation : (if u = p then (-1 : Int) else 1) * (u : Int) =
      (p : Int) * yPrev - y)
    (hPrevBound : |yPrev| ≤ 1) (hBound : |y| ≤ 1) :
    (u = 0 ∧ yPrev = 0 ∧ y = 0) ∨
      (u = 1 ∧ yPrev = 0 ∧ y = -1) ∨
      (u = p - 1 ∧ yPrev = 1 ∧ y = 1) ∨
      (u = p ∧ yPrev = -1 ∧ y = 0) := by
  rcases abs_le.mp hPrevBound with ⟨hPrevLower, hPrevUpper⟩
  rcases abs_le.mp hBound with ⟨hLower, hUpper⟩
  by_cases hup : u = p
  · simp only [if_pos hup] at hEquation
    interval_cases yPrev <;> interval_cases y <;> omega
  · simp only [if_neg hup, one_mul] at hEquation
    interval_cases yPrev <;> interval_cases y <;> omega

/-- The scalar carry for the prescribed niveau-two profile satisfies the
four-row table at every index in its first half. -/
theorem prescribedNiveauTwo_scalarCarry_table_at
    {p f : Nat} {hf : 2 ≤ f}
    (sigma : PhantomWeight p f) (hp3 : 3 ≤ p)
    (P : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ P ↔ i + f ∉ P)
    (hPrescribed : ∀ k : Nat, k < f →
      ((k : ZMod (2 * f)) ∈ P ↔
        sigma.periodicU hf (k : ZMod (2 * f)) = p))
    {y : ZMod (2 * f) → Int}
    (hy : CarryEquation p
      (niveauTwoScalarCarryInput hf sigma P hComplementary) y)
    (hyBound : ∀ i, |y i| ≤ 1) (k : Nat) (hk : k < f) :
    let i : ZMod (2 * f) := k
    let u := sigma.periodicU hf i
    (u = 0 ∧ y (i - 1) = 0 ∧ y i = 0) ∨
      (u = 1 ∧ y (i - 1) = 0 ∧ y i = -1) ∨
      (u = p - 1 ∧ y (i - 1) = 1 ∧ y i = 1) ∨
      (u = p ∧ y (i - 1) = -1 ∧ y i = 0) := by
  dsimp only
  have hEquation := hy (k : ZMod (2 * f))
  have hEquation' :
      (if sigma.periodicU hf (k : ZMod (2 * f)) = p then (-1 : Int) else 1) *
          (sigma.periodicU hf (k : ZMod (2 * f)) : Int) =
        (p : Int) * y ((k : ZMod (2 * f)) - 1) -
          y (k : ZMod (2 * f)) := by
    simpa [niveauTwoScalarCarryInput, Profile.sign, Profile.indicator,
      Profile.Contains, Profile.set, hPrescribed k hk] using hEquation
  exact prescribedNiveauTwo_scalarCarry_table hp3
    (sigma.u_le (periodicIndex hf (k : ZMod (2 * f)))) hEquation'
    (hyBound ((k : ZMod (2 * f)) - 1)) (hyBound (k : ZMod (2 * f)))

/-- A bounded anti-periodic scalar carry has zero carries at both ends of the
first half when the zeroth source coordinate is zero. -/
theorem prescribedNiveauTwo_scalarCarry_zero_boundary
    {p f : Nat} {hf : 2 ≤ f} (sigma : PhantomWeight p f) (hp3 : 3 ≤ p)
    (P : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ P ↔ i + f ∉ P)
    {y : ZMod (2 * f) → Int}
    (hy : CarryEquation p
      (niveauTwoScalarCarryInput hf sigma P hComplementary) y)
    (hyAnti : ∀ i, y (i + f) = -y i)
    (hyBound : ∀ i, |y i| ≤ 1) (hZero : sigma.u 0 = 0) :
    y 0 = 0 ∧ y (f - 1 : Nat) = 0 := by
  let last : ZMod (2 * f) := (f - 1 : Nat)
  have hLastCast :
      ((f - 1 : Nat) : ZMod (2 * f)) = (f : ZMod (2 * f)) - 1 := by
    have hfSplit : f = (f - 1) + 1 := by omega
    have hCast := congrArg (fun n : Nat ↦ (n : ZMod (2 * f))) hfSplit
    simp only [Nat.cast_add, Nat.cast_one] at hCast
    rw [hCast]
    ring
  have hLastAddHalf : last + f = (0 : ZMod (2 * f)) - 1 := by
    dsimp only [last]
    rw [hLastCast]
    calc
      (f : ZMod (2 * f)) - 1 + f =
          ((2 * f : Nat) : ZMod (2 * f)) - 1 := by
            push_cast
            ring
      _ = 0 - 1 := by rw [ZMod.natCast_self]
  have hAntiLast : y ((0 : ZMod (2 * f)) - 1) = -y last := by
    simpa only [hLastAddHalf] using hyAnti last
  have hEquation := hy (0 : ZMod (2 * f))
  have hPeriodicZero : sigma.periodicU hf (0 : ZMod (2 * f)) = 0 := by
    rw [PhantomWeight.periodicU, periodicIndex_eq_castHom]
    simpa only [map_zero] using hZero
  have hEquationZero :
      (0 : Int) = (p : Int) * y ((0 : ZMod (2 * f)) - 1) - y 0 := by
    simpa [niveauTwoScalarCarryInput, hPeriodicZero] using hEquation
  have hZeroBound := hyBound (0 : ZMod (2 * f))
  have hLastBound := hyBound last
  rcases abs_le.mp hZeroBound with ⟨hZeroLower, hZeroUpper⟩
  rcases abs_le.mp hLastBound with ⟨hLastLower, hLastUpper⟩
  rw [hAntiLast] at hEquationZero
  interval_cases y last <;> interval_cases y (0 : ZMod (2 * f)) <;>
    omega

/-- A bounded anti-periodic scalar carry has zero carries at both ends of
the translated half-cycle beginning at any zero source coordinate. -/
theorem prescribedNiveauTwo_scalarCarry_zero_boundary_at
    {p f : Nat} {hf : 2 ≤ f} (sigma : PhantomWeight p f) (hp3 : 3 ≤ p)
    (P : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ P ↔ i + f ∉ P)
    {y : ZMod (2 * f) → Int}
    (hy : CarryEquation p
      (niveauTwoScalarCarryInput hf sigma P hComplementary) y)
    (hyAnti : ∀ i, y (i + f) = -y i)
    (hyBound : ∀ i, |y i| ≤ 1) (a : ZMod (2 * f))
    (hZero : sigma.periodicU hf a = 0) :
    y a = 0 ∧ y (a + (f - 1 : Nat)) = 0 := by
  let last : ZMod (2 * f) := a + (f - 1 : Nat)
  have hLastAddHalf : last + f = a - 1 := by
    dsimp only [last]
    have hfSplit : f = (f - 1) + 1 := by omega
    have hCast := congrArg (fun n : Nat ↦ (n : ZMod (2 * f))) hfSplit
    simp only [Nat.cast_add, Nat.cast_one] at hCast
    calc
      a + ((f - 1 : Nat) : ZMod (2 * f)) + f =
          a + ((2 * f : Nat) : ZMod (2 * f)) - 1 := by
            push_cast
            rw [hCast]
            ring
      _ = a - 1 := by rw [ZMod.natCast_self, add_zero]
  have hAntiLast : y (a - 1) = -y last := by
    simpa only [hLastAddHalf] using hyAnti last
  have hEquation := hy a
  have hEquationZero :
      (0 : Int) = (p : Int) * y (a - 1) - y a := by
    simpa [niveauTwoScalarCarryInput, hZero] using hEquation
  have hAtBound := hyBound a
  have hLastBound := hyBound last
  rcases abs_le.mp hAtBound with ⟨hAtLower, hAtUpper⟩
  rcases abs_le.mp hLastBound with ⟨hLastLower, hLastUpper⟩
  rw [hAntiLast] at hEquationZero
  have hAt : y a = 0 := by
    interval_cases y last <;> interval_cases y a <;> omega
  have hLast : y last = 0 := by
    interval_cases y last <;> interval_cases y a <;> omega
  exact ⟨hAt, by simpa only [last] using hLast⟩

/-- The prescribed scalar-carry table at an arbitrary doubled index. -/
theorem prescribedNiveauTwo_scalarCarry_table_at_index
    {p f : Nat} {hf : 2 ≤ f}
    (sigma : PhantomWeight p f) (hp3 : 3 ≤ p)
    (P : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ P ↔ i + f ∉ P)
    {y : ZMod (2 * f) → Int}
    (hy : CarryEquation p
      (niveauTwoScalarCarryInput hf sigma P hComplementary) y)
    (hyBound : ∀ i, |y i| ≤ 1) (i : ZMod (2 * f))
    (hPrescribed : i ∈ P ↔ sigma.periodicU hf i = p) :
    let u := sigma.periodicU hf i
    (u = 0 ∧ y (i - 1) = 0 ∧ y i = 0) ∨
      (u = 1 ∧ y (i - 1) = 0 ∧ y i = -1) ∨
      (u = p - 1 ∧ y (i - 1) = 1 ∧ y i = 1) ∨
      (u = p ∧ y (i - 1) = -1 ∧ y i = 0) := by
  dsimp only
  have hEquation := hy i
  have hEquation' :
      (if sigma.periodicU hf i = p then (-1 : Int) else 1) *
          (sigma.periodicU hf i : Int) =
        (p : Int) * y (i - 1) - y i := by
    simpa [niveauTwoScalarCarryInput, Profile.sign, Profile.indicator,
      Profile.Contains, Profile.set, hPrescribed] using hEquation
  exact prescribedNiveauTwo_scalarCarry_table hp3
    (sigma.u_le (periodicIndex hf i)) hEquation'
    (hyBound (i - 1)) (hyBound i)

/-- Starting at an arbitrary zero source coordinate, the translated
first-half scalar-carry table forces every crossed coordinate and carry to
vanish unless an adjacent source pair is `(1, p)`. -/
theorem prescribedNiveauTwo_scalarCarry_translatedFirstHalf_zero
    {p f : Nat} {hf : 2 ≤ f} (sigma : PhantomWeight p f) (hp3 : 3 ≤ p)
    (P : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ P ↔ i + f ∉ P)
    (a : ZMod (2 * f))
    (hPrescribed : ∀ k : Nat, k < f →
      (a + (k : Nat) ∈ P ↔ sigma.periodicU hf (a + (k : Nat)) = p))
    {y : ZMod (2 * f) → Int}
    (hy : CarryEquation p
      (niveauTwoScalarCarryInput hf sigma P hComplementary) y)
    (hyBound : ∀ i, |y i| ≤ 1)
    (hSourceZero : sigma.periodicU hf a = 0)
    (hBoundary : y a = 0 ∧ y (a + (f - 1 : Nat)) = 0)
    (hNoOneP : ∀ i : ZMod f, (sigma.u i, sigma.u (i + 1)) ≠ (1, p)) :
    ∀ k : Nat, k < f →
      sigma.periodicU hf (a + (k : Nat)) = 0 ∧
        y (a + (k : Nat)) = 0 := by
  intro k hk
  induction k with
  | zero =>
      simpa only [Nat.cast_zero, add_zero] using
        And.intro hSourceZero hBoundary.1
  | succ k ih =>
      have hklt : k < f := by omega
      have hPrev := ih hklt
      let i : ZMod (2 * f) := a + (k + 1 : Nat)
      have hPred : i - 1 = a + (k : Nat) := by
        dsimp only [i]
        push_cast
        ring
      have hTable := prescribedNiveauTwo_scalarCarry_table_at_index sigma hp3
        P hComplementary hy hyBound i
        (by simpa only [i] using hPrescribed (k + 1) hk)
      dsimp only at hTable
      rw [hPred] at hTable
      rcases hTable with hZero | hOne | hPmOne | hP
      · simpa only [i] using And.intro hZero.1 hZero.2.2
      · by_cases hNext : k + 2 < f
        · let next : ZMod (2 * f) := a + (k + 2 : Nat)
          have hNextPred : next - 1 = i := by
            dsimp only [next, i]
            push_cast
            ring
          have hNextTable := prescribedNiveauTwo_scalarCarry_table_at_index
            sigma hp3 P hComplementary hy hyBound next
            (by simpa only [next] using hPrescribed (k + 2) hNext)
          dsimp only at hNextTable
          rw [hNextPred] at hNextTable
          have hNextP : sigma.periodicU hf next = p := by
            rcases hNextTable with hNextZero | hNextOne | hNextPmOne | hNextP
            · omega
            · omega
            · omega
            · exact hNextP.1
          have hCurrentU : sigma.u (periodicIndex hf i) = 1 := by
            simpa only [PhantomWeight.periodicU] using hOne.1
          have hNextU : sigma.u (periodicIndex hf i + 1) = p := by
            have hPeriodicNext : periodicIndex hf next = periodicIndex hf i + 1 := by
              dsimp only [next, i]
              rw [periodicIndex_eq_castHom, periodicIndex_eq_castHom]
              simp only [map_add, map_natCast]
              push_cast
              ring
            rw [← hPeriodicNext]
            simpa only [PhantomWeight.periodicU] using hNextP
          exact False.elim (hNoOneP (periodicIndex hf i)
            (Prod.ext hCurrentU hNextU))
        · have hkLast : k + 1 = f - 1 := by omega
          have hiLast : i = a + (f - 1 : Nat) := by
            dsimp only [i]
            rw [hkLast]
          rw [hiLast] at hOne
          exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact False.elim (by omega)

/-- Vanishing on any translated half-cycle covers every cyclic source
coordinate. -/
theorem translatedFirstHalf_periodicU_zero_implies_all_source_zero
    {p f : Nat} {hf : 2 ≤ f} (sigma : PhantomWeight p f)
    (a : ZMod (2 * f))
    (hFirst : ∀ k : Nat, k < f →
      sigma.periodicU hf (a + (k : Nat)) = 0) :
    ∀ i, sigma.u i = 0 := by
  letI : NeZero f := ⟨by omega⟩
  intro i
  let k := (i - periodicIndex hf a).val
  have hk : k < f := ZMod.val_lt (i - periodicIndex hf a)
  have hAt := hFirst k hk
  have hLift : shiftedFirstLift hf a i = a + (k : Nat) := rfl
  rw [← hLift, PhantomWeight.periodicU,
    periodicIndex_shiftedFirstLift hf a i] at hAt
  exact hAt

/-- Starting from the two zero boundary carries, the prescribed scalar-carry
table forces every first-half carry and source coordinate to vanish unless an
adjacent source pair is `(1, p)`. -/
theorem prescribedNiveauTwo_scalarCarry_firstHalf_zero
    {p f : Nat} {hf : 2 ≤ f} (sigma : PhantomWeight p f) (hp3 : 3 ≤ p)
    (P : Set (ZMod (2 * f)))
    (hComplementary : ∀ i, i ∈ P ↔ i + f ∉ P)
    (hPrescribed : ∀ k : Nat, k < f →
      ((k : ZMod (2 * f)) ∈ P ↔
        sigma.periodicU hf (k : ZMod (2 * f)) = p))
    {y : ZMod (2 * f) → Int}
    (hy : CarryEquation p
      (niveauTwoScalarCarryInput hf sigma P hComplementary) y)
    (hyBound : ∀ i, |y i| ≤ 1) (hSourceZero : sigma.u 0 = 0)
    (hBoundary : y 0 = 0 ∧ y (f - 1 : Nat) = 0)
    (hNoOneP : ∀ i : ZMod f, (sigma.u i, sigma.u (i + 1)) ≠ (1, p)) :
    ∀ k : Nat, k < f →
      sigma.periodicU hf (k : ZMod (2 * f)) = 0 ∧
        y (k : ZMod (2 * f)) = 0 := by
  intro k hk
  induction k with
  | zero =>
      constructor
      · rw [PhantomWeight.periodicU, periodicIndex_natCast hf 0 (by omega)]
        simpa only [Nat.cast_zero] using hSourceZero
      · simpa only [Nat.cast_zero] using hBoundary.1
  | succ k ih =>
      have hklt : k < f := by omega
      have hPrev := ih hklt
      have hTable := prescribedNiveauTwo_scalarCarry_table_at sigma hp3 P
        hComplementary hPrescribed hy hyBound (k + 1) hk
      dsimp only at hTable
      have hPredCast :
          ((k + 1 : Nat) : ZMod (2 * f)) - 1 =
            (k : ZMod (2 * f)) := by
        push_cast
        ring
      rw [hPredCast] at hTable
      rcases hTable with hZero | hOne | hPmOne | hP
      · exact ⟨hZero.1, hZero.2.2⟩
      · by_cases hNext : k + 2 < f
        · have hNextTable :=
            prescribedNiveauTwo_scalarCarry_table_at sigma hp3 P
              hComplementary hPrescribed hy hyBound (k + 2) hNext
          dsimp only at hNextTable
          have hPredCast :
              ((k + 2 : Nat) : ZMod (2 * f)) - 1 =
                ((k + 1 : Nat) : ZMod (2 * f)) := by
            push_cast
            ring
          rw [hPredCast] at hNextTable
          have hNextP :
              sigma.periodicU hf ((k + 2 : Nat) : ZMod (2 * f)) = p := by
            rcases hNextTable with hNextZero | hNextOne | hNextPmOne | hNextP
            · omega
            · omega
            · omega
            · exact hNextP.1
          have hCurrentU : sigma.u ((k + 1 : Nat) : ZMod f) = 1 := by
            have hPeriodicCurrent := periodicIndex_natCast hf (k + 1) hk
            rw [PhantomWeight.periodicU, hPeriodicCurrent] at hOne
            exact hOne.1
          have hNextU : sigma.u (((k + 1 : Nat) : ZMod f) + 1) = p := by
            have hCast :
                (((k + 1 : Nat) : ZMod f) + 1) =
                  ((k + 2 : Nat) : ZMod f) := by
              push_cast
              ring
            rw [hCast]
            have hPeriodicNext := periodicIndex_natCast hf (k + 2) hNext
            rw [PhantomWeight.periodicU, hPeriodicNext] at hNextP
            exact hNextP
          exact False.elim (hNoOneP ((k + 1 : Nat) : ZMod f)
            (Prod.ext hCurrentU hNextU))
        · have hkLast : k + 1 = f - 1 := by omega
          have hCast :
              ((k + 1 : Nat) : ZMod (2 * f)) =
                ((f - 1 : Nat) : ZMod (2 * f)) := by
            exact congrArg (fun n : Nat ↦ (n : ZMod (2 * f))) hkLast
          rw [hCast] at hOne
          exact False.elim (by omega)
      · exact False.elim (by omega)
      · exact False.elim (by omega)

/-- Vanishing of the periodically interpreted source coordinates throughout
the first half is equivalent to vanishing of every cyclic source coordinate. -/
theorem firstHalf_periodicU_zero_implies_all_source_zero
    {p f : Nat} {hf : 2 ≤ f} (sigma : PhantomWeight p f)
    (hFirst : ∀ k : Nat, k < f →
      sigma.periodicU hf (k : ZMod (2 * f)) = 0) :
    ∀ i, sigma.u i = 0 := by
  letI : NeZero f := ⟨by omega⟩
  intro i
  have hi := hFirst i.val i.val_lt
  have hPeriodic := periodicIndex_natCast hf i.val i.val_lt
  rw [PhantomWeight.periodicU, hPeriodic] at hi
  rw [ZMod.natCast_zmod_val] at hi
  exact hi

/-- Part (i) of `lem:x-negative-u-positive` for a niveau-one profile: two
negative empty-profile carries, a positive source coordinate, and a zero
preceding paired sum force membership in the profile. -/
-- KLSposet.Pinning.niveauOne_negativeCarries_positiveCoordinate_sumPrevZero_mem formalizes \label{lem:x-negative-u-positive} in poset.tex.
theorem niveauOne_negativeCarries_positiveCoordinate_sumPrevZero_mem
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈ compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod f)
    (hNegativePrev : pin.pinnedNiveauOneCarry ∅ hEmpty (i - 1) < 0)
    (hNegative : pin.pinnedNiveauOneCarry ∅ hEmpty i < 0)
    (huPositive : 0 < sigma.u i)
    (hSumPrev :
      pin.pairedCarrySum hEmpty (.niveauOne J) hJ (i - 1) = 0) :
    i ∈ J := by
  by_contra hi
  by_cases hExceptional : ExceptionalCarryPair sigma sigma'
  · have hpEq : p = 3 := hExceptional.1
    subst p
    have hPair :
        profileCharacterPair (by omega) hf chars sigma (.niveauOne J) =
          profileCharacterPair (by omega) hf chars sigma'
            (.niveauOne (pin.niveauOneTarget J hJ)) := by
      rw [← pin.niveauOneTarget_spec J hJ]
      exact pin.target_pair_eq (.niveauOne J) hJ
    rcases niveauOneExceptionalProfiles_of_pair_eq hf chars sigma sigma'
        hExceptional.2.1 hExceptional.2.2.1 hExceptional.2.2.2 J
        (pin.niveauOneTarget J hJ) hPair with hFull | hEmptySource
    · exact hi (hFull.1 i)
    · have hJEq : J = ∅ := by
        ext k
        simp [hEmptySource.1 k]
      subst J
      have hProof : hJ = hEmpty := Subsingleton.elim _ _
      subst hJ
      have hDouble :=
        pin.two_mul_pairedCarrySum hEmpty (.niveauOne (∅ : Set (ZMod f)))
          hEmpty (i - 1)
      simp only [sameNiveauCarry, baseCarryAt] at hDouble
      omega
  · have hBounds :
        (∀ k, |pin.pairedCarrySum hEmpty (.niveauOne J) hJ k| ≤ 2) ∧
          ∀ k, |pin.pairedCarryDifference hEmpty (.niveauOne J) hJ k| ≤ 2 := by
      rcases pin.pairedCarry_bounds_or_exception hp3 hEmpty (.niveauOne J) hJ with
        hBounds | hExceptional'
      · exact hBounds
      · exact False.elim (hExceptional hExceptional')
    have hNegativeAt : pin.baseCarryAt hEmpty (.niveauOne J) i < 0 := by
      simpa only [baseCarryAt] using hNegative
    have hSigns :=
      pin.pairedCarry_sign_of_base_negative_of_not_exception hp3 hExceptional
        hEmpty (.niveauOne J) hJ i hNegativeAt
    rcases (pin.niveauOnePairedCarryAlternative_normalized hEmpty J hJ i).2 hi with
      hSumEquation | hDifferenceRecurrence
    · have huPositiveInt : (0 : Int) < (sigma.u i : Int) := by
        exact_mod_cast huPositive
      rw [hSumPrev] at hSumEquation
      simp only [mul_zero, zero_sub] at hSumEquation
      omega
    · have hDifferenceZero := boundedHomogeneousPair_eq_zero hp3
        (hBounds.2 (i - 1)) (hBounds.2 i) hDifferenceRecurrence
      have hSumDouble :=
        pin.two_mul_pairedCarrySum hEmpty (.niveauOne J) hJ (i - 1)
      have hDifferenceDouble :=
        pin.two_mul_pairedCarryDifference hEmpty (.niveauOne J) hJ (i - 1)
      have hNegativePrevAt :
          pin.baseCarryAt hEmpty (.niveauOne J) (i - 1) < 0 := by
        simpa only [baseCarryAt] using hNegativePrev
      omega

/-- Part (i) of `lem:x-negative-u-positive` for a niveau-two profile, with
the source coordinate interpreted periodically on the doubled index set. -/
-- KLSposet.Pinning.niveauTwo_negativeCarries_positiveCoordinate_sumPrevZero_mem formalizes \label{lem:x-negative-u-positive} in poset.tex.
theorem niveauTwo_negativeCarries_positiveCoordinate_sumPrevZero_mem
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
    (hNegativePrev :
      pin.baseCarryAt hEmpty (.niveauTwo J hComplementary) (i - 1) < 0)
    (hNegative : pin.baseCarryAt hEmpty (.niveauTwo J hComplementary) i < 0)
    (huPositive : 0 < sigma.periodicU hf i)
    (hSumPrev : pin.pairedCarrySum hEmpty (.niveauTwo J hComplementary) hJ
      (i - 1) = 0) :
    i ∈ J := by
  by_contra hi
  by_cases hExceptional : ExceptionalCarryPair sigma sigma'
  · have hpEq : p = 3 := hExceptional.1
    subst p
    have hPair :
        profileCharacterPair (by omega) hf chars sigma
            (.niveauTwo J hComplementary) =
          profileCharacterPair (by omega) hf chars sigma'
            (.niveauTwo (pin.niveauTwoTarget J hComplementary hJ)
              (pin.niveauTwoTarget_complementary J hComplementary hJ)) := by
      rw [← pin.niveauTwoTarget_spec J hComplementary hJ]
      exact pin.target_pair_eq (.niveauTwo J hComplementary) hJ
    exact (niveauTwoExceptionalProfiles_ne_of_pair_eq hf chars sigma sigma'
      hExceptional.2.1 hExceptional.2.2.1 hExceptional.2.2.2 J
      (pin.niveauTwoTarget J hComplementary hJ) hComplementary
      (pin.niveauTwoTarget_complementary J hComplementary hJ)) hPair
  · have hBounds :
        (∀ k, |pin.pairedCarrySum hEmpty (.niveauTwo J hComplementary) hJ k| ≤ 2) ∧
          ∀ k,
            |pin.pairedCarryDifference hEmpty (.niveauTwo J hComplementary) hJ k| ≤ 2 := by
      rcases pin.pairedCarry_bounds_or_exception hp3 hEmpty
          (.niveauTwo J hComplementary) hJ with hBounds | hExceptional'
      · exact hBounds
      · exact False.elim (hExceptional hExceptional')
    have hSigns :=
      pin.pairedCarry_sign_of_base_negative_of_not_exception hp3 hExceptional
        hEmpty (.niveauTwo J hComplementary) hJ i hNegative
    rcases (pin.niveauTwoPairedCarryAlternative_normalized hEmpty J
        hComplementary hJ i).2 hi with hSumEquation | hDifferenceRecurrence
    · have huPositiveInt :
          (0 : Int) < (sigma.periodicU hf i : Int) := by
        exact_mod_cast huPositive
      rw [hSumPrev] at hSumEquation
      simp only [mul_zero, zero_sub] at hSumEquation
      omega
    · have hDifferenceZero := boundedHomogeneousPair_eq_zero hp3
        (hBounds.2 (i - 1)) (hBounds.2 i) hDifferenceRecurrence
      have hSumDouble := pin.two_mul_pairedCarrySum hEmpty
        (.niveauTwo J hComplementary) hJ (i - 1)
      have hDifferenceDouble := pin.two_mul_pairedCarryDifference hEmpty
        (.niveauTwo J hComplementary) hJ (i - 1)
      omega

/-- The local dichotomy `eq:u-pos-alt-1` for a niveau-one profile, in the
three-index configuration of part (ii) of `lem:x-negative-u-positive`. -/
-- KLSposet.Pinning.niveauOne_positiveCoordinate_local_alternative formalizes \label{eq:u-pos-alt-1} in poset.tex.
theorem niveauOne_positiveCoordinate_local_alternative
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈ compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod f) (hPrevNot : i - 1 ∉ J) (hi : i ∈ J)
    (hNegative : pin.pinnedNiveauOneCarry ∅ hEmpty i < 0)
    (huPositive : 0 < sigma.u i) :
    (pin.pairedCarrySum hEmpty (.niveauOne J) hJ (i - 1) = 0 ∧
        pin.pairedCarrySum hEmpty (.niveauOne J) hJ i = 0) ∨
      (pin.pairedCarryDifference hEmpty (.niveauOne J) hJ (i - 1) = 1 ∧
        (sigma.u i : Int) = (p : Int) -
          pin.pairedCarryDifference hEmpty (.niveauOne J) hJ i) := by
  by_cases hExceptional : ExceptionalCarryPair sigma sigma'
  · have hpEq : p = 3 := hExceptional.1
    subst p
    have hPair :
        profileCharacterPair (by omega) hf chars sigma (.niveauOne J) =
          profileCharacterPair (by omega) hf chars sigma'
            (.niveauOne (pin.niveauOneTarget J hJ)) := by
      rw [← pin.niveauOneTarget_spec J hJ]
      exact pin.target_pair_eq (.niveauOne J) hJ
    rcases niveauOneExceptionalProfiles_of_pair_eq hf chars sigma sigma'
        hExceptional.2.1 hExceptional.2.2.1 hExceptional.2.2.2 J
        (pin.niveauOneTarget J hJ) hPair with hFull | hEmptySource
    · exact False.elim (hPrevNot (hFull.1 (i - 1)))
    · exact False.elim (hEmptySource.1 i hi)
  · have hBounds :
        (∀ k, |pin.pairedCarrySum hEmpty (.niveauOne J) hJ k| ≤ 2) ∧
          ∀ k, |pin.pairedCarryDifference hEmpty (.niveauOne J) hJ k| ≤ 2 := by
      rcases pin.pairedCarry_bounds_or_exception hp3 hEmpty (.niveauOne J) hJ with
        hBounds | hExceptional'
      · exact hBounds
      · exact False.elim (hExceptional hExceptional')
    have hNegativeAt : pin.baseCarryAt hEmpty (.niveauOne J) i < 0 := by
      simpa only [baseCarryAt] using hNegative
    have hSigns :=
      pin.pairedCarry_sign_of_base_negative_of_not_exception hp3 hExceptional
        hEmpty (.niveauOne J) hJ i hNegativeAt
    rcases (pin.niveauOnePairedCarryAlternative_normalized hEmpty J hJ i).1 hi with
      hSumRecurrence | hDifferenceEquation
    · exact Or.inl (boundedHomogeneousPair_eq_zero hp3
        (hBounds.1 (i - 1)) (hBounds.1 i) hSumRecurrence)
    · let dPrev := pin.pairedCarryDifference hEmpty (.niveauOne J) hJ (i - 1)
      let dAt := pin.pairedCarryDifference hEmpty (.niveauOne J) hJ i
      have hEquation : (sigma.u i : Int) = (p : Int) * dPrev - dAt := by
        simpa only [dPrev, dAt] using hDifferenceEquation
      have hPrevBound : |dPrev| ≤ 2 := by
        simpa only [dPrev] using hBounds.2 (i - 1)
      have hAtBound : |dAt| ≤ 2 := by
        simpa only [dAt] using hBounds.2 i
      rcases abs_le.mp hPrevBound with ⟨hPrevLower, hPrevUpper⟩
      rcases abs_le.mp hAtBound with ⟨hAtLower, hAtUpper⟩
      have hAtNonnegative : 0 ≤ dAt := by simpa only [dAt] using hSigns.2
      have huPositiveInt : (0 : Int) < (sigma.u i : Int) := by
        exact_mod_cast huPositive
      have huLeInt : (sigma.u i : Int) ≤ (p : Int) := by
        exact_mod_cast sigma.u_le i
      have hPrev : dPrev = 1 := by
        interval_cases dPrev <;> omega
      exact Or.inr ⟨by simpa only [dPrev] using hPrev, by
        simpa only [dAt, hPrev, mul_one] using hEquation⟩

/-- The local dichotomy `eq:u-pos-alt-1` for a niveau-two profile, with
periodic source coordinates. -/
-- KLSposet.Pinning.niveauTwo_positiveCoordinate_local_alternative formalizes \label{eq:u-pos-alt-1} in poset.tex.
theorem niveauTwo_positiveCoordinate_local_alternative
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f))) (hComplementary : ∀ k, k ∈ J ↔ k + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod (2 * f)) (hi : i ∈ J)
    (hNegative : pin.baseCarryAt hEmpty (.niveauTwo J hComplementary) i < 0)
    (huPositive : 0 < sigma.periodicU hf i) :
    (pin.pairedCarrySum hEmpty (.niveauTwo J hComplementary) hJ (i - 1) = 0 ∧
        pin.pairedCarrySum hEmpty (.niveauTwo J hComplementary) hJ i = 0) ∨
      (pin.pairedCarryDifference hEmpty (.niveauTwo J hComplementary) hJ
          (i - 1) = 1 ∧
        (sigma.periodicU hf i : Int) = (p : Int) -
          pin.pairedCarryDifference hEmpty (.niveauTwo J hComplementary) hJ i) := by
  by_cases hExceptional : ExceptionalCarryPair sigma sigma'
  · have hpEq : p = 3 := hExceptional.1
    subst p
    have hPair :
        profileCharacterPair (by omega) hf chars sigma
            (.niveauTwo J hComplementary) =
          profileCharacterPair (by omega) hf chars sigma'
            (.niveauTwo (pin.niveauTwoTarget J hComplementary hJ)
              (pin.niveauTwoTarget_complementary J hComplementary hJ)) := by
      rw [← pin.niveauTwoTarget_spec J hComplementary hJ]
      exact pin.target_pair_eq (.niveauTwo J hComplementary) hJ
    exact False.elim ((niveauTwoExceptionalProfiles_ne_of_pair_eq hf chars
      sigma sigma' hExceptional.2.1 hExceptional.2.2.1 hExceptional.2.2.2 J
      (pin.niveauTwoTarget J hComplementary hJ) hComplementary
      (pin.niveauTwoTarget_complementary J hComplementary hJ)) hPair)
  · have hBounds :
        (∀ k,
            |pin.pairedCarrySum hEmpty (.niveauTwo J hComplementary) hJ k| ≤ 2) ∧
          ∀ k,
            |pin.pairedCarryDifference hEmpty (.niveauTwo J hComplementary) hJ k| ≤ 2 := by
      rcases pin.pairedCarry_bounds_or_exception hp3 hEmpty
          (.niveauTwo J hComplementary) hJ with hBounds | hExceptional'
      · exact hBounds
      · exact False.elim (hExceptional hExceptional')
    have hSigns :=
      pin.pairedCarry_sign_of_base_negative_of_not_exception hp3 hExceptional
        hEmpty (.niveauTwo J hComplementary) hJ i hNegative
    rcases (pin.niveauTwoPairedCarryAlternative_normalized hEmpty J
        hComplementary hJ i).1 hi with hSumRecurrence | hDifferenceEquation
    · exact Or.inl (boundedHomogeneousPair_eq_zero hp3
        (hBounds.1 (i - 1)) (hBounds.1 i) hSumRecurrence)
    · let dPrev := pin.pairedCarryDifference hEmpty
        (.niveauTwo J hComplementary) hJ (i - 1)
      let dAt := pin.pairedCarryDifference hEmpty
        (.niveauTwo J hComplementary) hJ i
      have hEquation :
          (sigma.periodicU hf i : Int) = (p : Int) * dPrev - dAt := by
        simpa only [dPrev, dAt] using hDifferenceEquation
      have hPrevBound : |dPrev| ≤ 2 := by
        simpa only [dPrev] using hBounds.2 (i - 1)
      have hAtBound : |dAt| ≤ 2 := by
        simpa only [dAt] using hBounds.2 i
      rcases abs_le.mp hPrevBound with ⟨hPrevLower, hPrevUpper⟩
      rcases abs_le.mp hAtBound with ⟨hAtLower, hAtUpper⟩
      have hAtNonnegative : 0 ≤ dAt := by simpa only [dAt] using hSigns.2
      have huPositiveInt : (0 : Int) < (sigma.periodicU hf i : Int) := by
        exact_mod_cast huPositive
      have huLeInt : (sigma.periodicU hf i : Int) ≤ (p : Int) := by
        exact_mod_cast sigma.u_le (periodicIndex hf i)
      have hPrev : dPrev = 1 := by
        interval_cases dPrev <;> omega
      exact Or.inr ⟨by simpa only [dPrev] using hPrev, by
        simpa only [dAt, hPrev, mul_one] using hEquation⟩

/-- Part (ii) of `lem:x-negative-u-positive` for a niveau-one profile. -/
-- KLSposet.Pinning.niveauOne_negativeCarries_positiveCoordinates_local_consequences formalizes \label{lem:x-negative-u-positive} in poset.tex.
theorem niveauOne_negativeCarries_positiveCoordinates_local_consequences
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod f))
    (hJ : Profile.niveauOne J ∈ compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod f) (hPrevNot : i - 1 ∉ J) (hi : i ∈ J) (hNextNot : i + 1 ∉ J)
    (hNegativePrev : pin.pinnedNiveauOneCarry ∅ hEmpty (i - 1) < 0)
    (hNegative : pin.pinnedNiveauOneCarry ∅ hEmpty i < 0)
    (hNegativeNext : pin.pinnedNiveauOneCarry ∅ hEmpty (i + 1) < 0)
    (huPositivePrev : 0 < sigma.u (i - 1))
    (huPositive : 0 < sigma.u i) (huPositiveNext : 0 < sigma.u (i + 1)) :
    (sigma.u (i - 1) : Int) = (p : Int) + 1 +
        pin.pinnedNiveauOneCarry ∅ hEmpty (i - 1) ∧
      (sigma.u i : Int) = (p : Int) -
        pin.pairedCarryDifference hEmpty (.niveauOne J) hJ i := by
  have hNotExceptional : ¬ ExceptionalCarryPair sigma sigma' := by
    intro hExceptional
    have hpEq : p = 3 := hExceptional.1
    subst p
    have hPair :
        profileCharacterPair (by omega) hf chars sigma (.niveauOne J) =
          profileCharacterPair (by omega) hf chars sigma'
            (.niveauOne (pin.niveauOneTarget J hJ)) := by
      rw [← pin.niveauOneTarget_spec J hJ]
      exact pin.target_pair_eq (.niveauOne J) hJ
    rcases niveauOneExceptionalProfiles_of_pair_eq hf chars sigma sigma'
        hExceptional.2.1 hExceptional.2.2.1 hExceptional.2.2.2 J
        (pin.niveauOneTarget J hJ) hPair with hFull | hEmptySource
    · exact hPrevNot (hFull.1 (i - 1))
    · exact hEmptySource.1 i hi
  have hBounds :
      (∀ k, |pin.pairedCarrySum hEmpty (.niveauOne J) hJ k| ≤ 2) ∧
        ∀ k, |pin.pairedCarryDifference hEmpty (.niveauOne J) hJ k| ≤ 2 := by
    rcases pin.pairedCarry_bounds_or_exception hp3 hEmpty (.niveauOne J) hJ with
      hBounds | hExceptional
    · exact hBounds
    · exact False.elim (hNotExceptional hExceptional)
  have hNegativePrevAt : pin.baseCarryAt hEmpty (.niveauOne J) (i - 1) < 0 := by
    simpa only [baseCarryAt] using hNegativePrev
  have hNegativeAt : pin.baseCarryAt hEmpty (.niveauOne J) i < 0 := by
    simpa only [baseCarryAt] using hNegative
  have hNegativeNextAt : pin.baseCarryAt hEmpty (.niveauOne J) (i + 1) < 0 := by
    simpa only [baseCarryAt] using hNegativeNext
  have hSignsPrev := pin.pairedCarry_sign_of_base_negative_of_not_exception hp3
    hNotExceptional hEmpty (.niveauOne J) hJ (i - 1) hNegativePrevAt
  have hSignsNext := pin.pairedCarry_sign_of_base_negative_of_not_exception hp3
    hNotExceptional hEmpty (.niveauOne J) hJ (i + 1) hNegativeNextAt
  rcases pin.niveauOne_positiveCoordinate_local_alternative hp3 hEmpty J hJ i
      hPrevNot hi hNegative huPositive with hSumZero | hDifference
  · rcases (pin.niveauOnePairedCarryAlternative_normalized hEmpty J hJ
        (i + 1)).2 hNextNot with hSumEquation | hDifferenceRecurrence
    · have huPositiveNextInt : (0 : Int) < (sigma.u (i + 1) : Int) := by
        exact_mod_cast huPositiveNext
      simp only [add_sub_cancel_right, hSumZero.2, mul_zero, zero_sub]
        at hSumEquation
      omega
    · have hDifferenceRecurrence' :
          (p : Int) * pin.pairedCarryDifference hEmpty (.niveauOne J) hJ i =
            pin.pairedCarryDifference hEmpty (.niveauOne J) hJ (i + 1) := by
        simpa only [add_sub_cancel_right] using hDifferenceRecurrence
      have hDifferenceZero := boundedHomogeneousPair_eq_zero hp3
        (hBounds.2 i) (hBounds.2 (i + 1)) hDifferenceRecurrence'
      have hSumDouble := pin.two_mul_pairedCarrySum hEmpty (.niveauOne J) hJ i
      have hDifferenceDouble :=
        pin.two_mul_pairedCarryDifference hEmpty (.niveauOne J) hJ i
      omega
  · rcases (pin.niveauOnePairedCarryAlternative_normalized hEmpty J hJ
        (i - 1)).2 hPrevNot with hSumEquation | hDifferenceRecurrence
    · let sPrevPrev := pin.pairedCarrySum hEmpty (.niveauOne J) hJ ((i - 1) - 1)
      let sPrev := pin.pairedCarrySum hEmpty (.niveauOne J) hJ (i - 1)
      have hEquation :
          -(sigma.u (i - 1) : Int) = (p : Int) * sPrevPrev - sPrev := by
        simpa only [sPrevPrev, sPrev] using hSumEquation
      have hPrevPrevBound : |sPrevPrev| ≤ 2 := by
        simpa only [sPrevPrev] using hBounds.1 ((i - 1) - 1)
      have hPrevBound : |sPrev| ≤ 2 := by
        simpa only [sPrev] using hBounds.1 (i - 1)
      rcases abs_le.mp hPrevPrevBound with ⟨hPrevPrevLower, hPrevPrevUpper⟩
      rcases abs_le.mp hPrevBound with ⟨hPrevLower, hPrevUpper⟩
      have hPrevNonpositive : sPrev ≤ 0 := by simpa only [sPrev] using hSignsPrev.1
      have huPrevPositiveInt : (0 : Int) < (sigma.u (i - 1) : Int) := by
        exact_mod_cast huPositivePrev
      have huPrevLeInt : (sigma.u (i - 1) : Int) ≤ (p : Int) := by
        exact_mod_cast sigma.u_le (i - 1)
      have hPrevPrev : sPrevPrev = -1 := by
        interval_cases sPrevPrev <;> omega
      have hEquationAfter :
          -(sigma.u (i - 1) : Int) = -(p : Int) - sPrev := by
        calc
          -(sigma.u (i - 1) : Int) = (p : Int) * sPrevPrev - sPrev := hEquation
          _ = -(p : Int) - sPrev := by rw [hPrevPrev]; ring
      have hSumDouble :=
        pin.two_mul_pairedCarrySum hEmpty (.niveauOne J) hJ (i - 1)
      have hDifferenceDouble :=
        pin.two_mul_pairedCarryDifference hEmpty (.niveauOne J) hJ (i - 1)
      simp only [baseCarryAt] at hSumDouble hDifferenceDouble
      have hDifferencePrev := hDifference.1
      constructor
      · dsimp only [sPrev] at hPrevNonpositive hEquationAfter
        omega
      · exact hDifference.2
    · let dPrevPrev :=
        pin.pairedCarryDifference hEmpty (.niveauOne J) hJ ((i - 1) - 1)
      have hPrevPrevBound : |dPrevPrev| ≤ 2 := by
        simpa only [dPrevPrev] using hBounds.2 ((i - 1) - 1)
      rcases abs_le.mp hPrevPrevBound with ⟨hPrevPrevLower, hPrevPrevUpper⟩
      have hRecurrence : (p : Int) * dPrevPrev = 1 := by
        simpa only [dPrevPrev, hDifference.1] using hDifferenceRecurrence
      interval_cases dPrevPrev <;> omega

/-- Part (ii) of `lem:x-negative-u-positive` for a niveau-two profile. -/
-- KLSposet.Pinning.niveauTwo_negativeCarries_positiveCoordinates_local_consequences formalizes \label{lem:x-negative-u-positive} in poset.tex.
theorem niveauTwo_negativeCarries_positiveCoordinates_local_consequences
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p)
    (hEmpty : Profile.niveauOne (∅ : Set (ZMod f)) ∈
      compatibleProfiles hp hf chars sigma sigma')
    (J : Set (ZMod (2 * f))) (hComplementary : ∀ k, k ∈ J ↔ k + f ∉ J)
    (hJ : Profile.niveauTwo J hComplementary ∈
      compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod (2 * f)) (hPrevNot : i - 1 ∉ J) (hi : i ∈ J)
    (hNextNot : i + 1 ∉ J)
    (hNegativePrev :
      pin.baseCarryAt hEmpty (.niveauTwo J hComplementary) (i - 1) < 0)
    (hNegative : pin.baseCarryAt hEmpty (.niveauTwo J hComplementary) i < 0)
    (hNegativeNext :
      pin.baseCarryAt hEmpty (.niveauTwo J hComplementary) (i + 1) < 0)
    (huPositivePrev : 0 < sigma.periodicU hf (i - 1))
    (huPositive : 0 < sigma.periodicU hf i)
    (huPositiveNext : 0 < sigma.periodicU hf (i + 1)) :
    (sigma.periodicU hf (i - 1) : Int) = (p : Int) + 1 +
        pin.baseCarryAt hEmpty (.niveauTwo J hComplementary) (i - 1) ∧
      (sigma.periodicU hf i : Int) = (p : Int) -
        pin.pairedCarryDifference hEmpty (.niveauTwo J hComplementary) hJ i := by
  have hNotExceptional : ¬ ExceptionalCarryPair sigma sigma' := by
    intro hExceptional
    have hpEq : p = 3 := hExceptional.1
    subst p
    have hPair :
        profileCharacterPair (by omega) hf chars sigma
            (.niveauTwo J hComplementary) =
          profileCharacterPair (by omega) hf chars sigma'
            (.niveauTwo (pin.niveauTwoTarget J hComplementary hJ)
              (pin.niveauTwoTarget_complementary J hComplementary hJ)) := by
      rw [← pin.niveauTwoTarget_spec J hComplementary hJ]
      exact pin.target_pair_eq (.niveauTwo J hComplementary) hJ
    exact (niveauTwoExceptionalProfiles_ne_of_pair_eq hf chars sigma sigma'
      hExceptional.2.1 hExceptional.2.2.1 hExceptional.2.2.2 J
      (pin.niveauTwoTarget J hComplementary hJ) hComplementary
      (pin.niveauTwoTarget_complementary J hComplementary hJ)) hPair
  have hBounds :
      (∀ k, |pin.pairedCarrySum hEmpty (.niveauTwo J hComplementary) hJ k| ≤ 2) ∧
        ∀ k,
          |pin.pairedCarryDifference hEmpty (.niveauTwo J hComplementary) hJ k| ≤ 2 := by
    rcases pin.pairedCarry_bounds_or_exception hp3 hEmpty
        (.niveauTwo J hComplementary) hJ with hBounds | hExceptional
    · exact hBounds
    · exact False.elim (hNotExceptional hExceptional)
  have hSignsPrev := pin.pairedCarry_sign_of_base_negative_of_not_exception hp3
    hNotExceptional hEmpty (.niveauTwo J hComplementary) hJ (i - 1) hNegativePrev
  have hSignsNext := pin.pairedCarry_sign_of_base_negative_of_not_exception hp3
    hNotExceptional hEmpty (.niveauTwo J hComplementary) hJ (i + 1) hNegativeNext
  rcases pin.niveauTwo_positiveCoordinate_local_alternative hp3 hEmpty J
      hComplementary hJ i hi hNegative huPositive with
    hSumZero | hDifference
  · rcases (pin.niveauTwoPairedCarryAlternative_normalized hEmpty J
        hComplementary hJ (i + 1)).2 hNextNot with
      hSumEquation | hDifferenceRecurrence
    · have huPositiveNextInt :
          (0 : Int) < (sigma.periodicU hf (i + 1) : Int) := by
        exact_mod_cast huPositiveNext
      simp only [add_sub_cancel_right, hSumZero.2, mul_zero, zero_sub]
        at hSumEquation
      omega
    · have hDifferenceRecurrence' :
          (p : Int) * pin.pairedCarryDifference hEmpty
              (.niveauTwo J hComplementary) hJ i =
            pin.pairedCarryDifference hEmpty (.niveauTwo J hComplementary) hJ
              (i + 1) := by
        simpa only [add_sub_cancel_right] using hDifferenceRecurrence
      have hDifferenceZero := boundedHomogeneousPair_eq_zero hp3
        (hBounds.2 i) (hBounds.2 (i + 1)) hDifferenceRecurrence'
      have hSumDouble := pin.two_mul_pairedCarrySum hEmpty
        (.niveauTwo J hComplementary) hJ i
      have hDifferenceDouble := pin.two_mul_pairedCarryDifference hEmpty
        (.niveauTwo J hComplementary) hJ i
      omega
  · rcases (pin.niveauTwoPairedCarryAlternative_normalized hEmpty J
        hComplementary hJ (i - 1)).2 hPrevNot with
      hSumEquation | hDifferenceRecurrence
    · let sPrevPrev := pin.pairedCarrySum hEmpty
        (.niveauTwo J hComplementary) hJ ((i - 1) - 1)
      let sPrev := pin.pairedCarrySum hEmpty
        (.niveauTwo J hComplementary) hJ (i - 1)
      have hEquation :
          -(sigma.periodicU hf (i - 1) : Int) =
            (p : Int) * sPrevPrev - sPrev := by
        simpa only [sPrevPrev, sPrev] using hSumEquation
      have hPrevPrevBound : |sPrevPrev| ≤ 2 := by
        simpa only [sPrevPrev] using hBounds.1 ((i - 1) - 1)
      have hPrevBound : |sPrev| ≤ 2 := by
        simpa only [sPrev] using hBounds.1 (i - 1)
      rcases abs_le.mp hPrevPrevBound with ⟨hPrevPrevLower, hPrevPrevUpper⟩
      rcases abs_le.mp hPrevBound with ⟨hPrevLower, hPrevUpper⟩
      have hPrevNonpositive : sPrev ≤ 0 := by simpa only [sPrev] using hSignsPrev.1
      have huPrevPositiveInt :
          (0 : Int) < (sigma.periodicU hf (i - 1) : Int) := by
        exact_mod_cast huPositivePrev
      have huPrevLeInt : (sigma.periodicU hf (i - 1) : Int) ≤ (p : Int) := by
        exact_mod_cast sigma.u_le (periodicIndex hf (i - 1))
      have hPrevPrev : sPrevPrev = -1 := by
        interval_cases sPrevPrev <;> omega
      have hEquationAfter :
          -(sigma.periodicU hf (i - 1) : Int) = -(p : Int) - sPrev := by
        calc
          -(sigma.periodicU hf (i - 1) : Int) =
              (p : Int) * sPrevPrev - sPrev := hEquation
          _ = -(p : Int) - sPrev := by rw [hPrevPrev]; ring
      have hSumDouble := pin.two_mul_pairedCarrySum hEmpty
        (.niveauTwo J hComplementary) hJ (i - 1)
      have hDifferenceDouble := pin.two_mul_pairedCarryDifference hEmpty
        (.niveauTwo J hComplementary) hJ (i - 1)
      have hDifferencePrev := hDifference.1
      constructor
      · dsimp only [sPrev] at hPrevNonpositive hEquationAfter
        omega
      · exact hDifference.2
    · let dPrevPrev := pin.pairedCarryDifference hEmpty
        (.niveauTwo J hComplementary) hJ ((i - 1) - 1)
      have hPrevPrevBound : |dPrevPrev| ≤ 2 := by
        simpa only [dPrevPrev] using hBounds.2 ((i - 1) - 1)
      rcases abs_le.mp hPrevPrevBound with ⟨hPrevPrevLower, hPrevPrevUpper⟩
      have hRecurrence : (p : Int) * dPrevPrev = 1 := by
        simpa only [dPrevPrev, hDifference.1] using hDifferenceRecurrence
      interval_cases dPrevPrev <;> omega

/-- The manuscript's signed pinned carry `epsilon_i^J x_i^J`, read on the
doubled cycle so that profiles of both niveaux can be compared at one index. -/
noncomputable def signedPinnedCarryAt
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Profile f) (hJ : J ∈ compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod (2 * f)) : Int :=
  match J with
  | .niveauOne S =>
      (Profile.niveauOne S).sign (periodicIndex hf i) *
        pin.pinnedNiveauOneCarry S hJ (periodicIndex hf i)
  | .niveauTwo S hS =>
      (Profile.niveauTwo S hS).sign i * pin.pinnedNiveauTwoCarry S hS hJ i

/-- The product of the source and pinned-target profile signs at a doubled
index.  It is the binary choice occurring after reducing the carry equation
modulo `p`. -/
noncomputable def sourceTargetSignProductAt
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Profile f) (hJ : J ∈ compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod (2 * f)) : Int :=
  match J with
  | .niveauOne S =>
      (Profile.niveauOne S).sign (periodicIndex hf i) *
        (Profile.niveauOne (pin.niveauOneTarget S hJ)).sign (periodicIndex hf i)
  | .niveauTwo S hS =>
      (Profile.niveauTwo S hS).sign i *
        (Profile.niveauTwo (pin.niveauTwoTarget S hS hJ)
          (pin.niveauTwoTarget_complementary S hS hJ)).sign i

/-- Reducing a pinned carry equation modulo `p` leaves one of the two
residues `u_i - u'_i` and `u_i + u'_i`, according to the product of the
source and target profile signs. -/
theorem signedPinnedCarryAt_mod_relation
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J : Profile f) (hJ : J ∈ compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod (2 * f)) :
    (p : Int) ∣ pin.signedPinnedCarryAt J hJ i -
      ((sigma.periodicU hf i : Int) -
        pin.sourceTargetSignProductAt J hJ i * (sigma'.periodicU hf i : Int)) := by
  classical
  cases J with
  | niveauOne S =>
      have hCarry := pin.pinnedNiveauOneCarry_spec S hJ (periodicIndex hf i)
      by_cases hiS : periodicIndex hf i ∈ S <;>
        by_cases hiT : periodicIndex hf i ∈ pin.niveauOneTarget S hJ
      all_goals
        simp [signedPinnedCarryAt, sourceTargetSignProductAt,
          niveauOneCarryInput, Profile.sign, Profile.indicator,
          Profile.Contains, Profile.set, PhantomWeight.periodicU, hiS, hiT]
          at hCarry ⊢
      all_goals
        refine ⟨(Profile.niveauOne S).sign (periodicIndex hf i) *
          pin.pinnedNiveauOneCarry S hJ (periodicIndex hf i - 1), ?_⟩
      all_goals
        simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hiS]
        omega
  | niveauTwo S hS =>
      have hCarry := pin.pinnedNiveauTwoCarry_spec S hS hJ i
      by_cases hiS : i ∈ S <;>
        by_cases hiT : i ∈ pin.niveauTwoTarget S hS hJ
      all_goals
        simp [signedPinnedCarryAt, sourceTargetSignProductAt,
          niveauTwoCarryInput, Profile.sign, Profile.indicator,
          Profile.Contains, Profile.set, PhantomWeight.periodicU, hiS, hiT]
          at hCarry ⊢
      all_goals
        refine ⟨(Profile.niveauTwo S hS).sign i *
          pin.pinnedNiveauTwoCarry S hS hJ (i - 1), ?_⟩
      all_goals
        simp [Profile.sign, Profile.indicator, Profile.Contains, Profile.set, hiS]
        omega

/-- Signed pinned carries attached to any two compatible profiles have the
same parity at every doubled index. -/
theorem signedPinnedCarryAt_sub_even
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (J K : Profile f)
    (hJ : J ∈ compatibleProfiles hp hf chars sigma sigma')
    (hK : K ∈ compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod (2 * f)) :
    Even (pin.signedPinnedCarryAt J hJ i - pin.signedPinnedCarryAt K hK i) := by
  classical
  have signChoice (M : Profile f) (k : M.Index) :
      M.sign k = 1 ∨ M.sign k = -1 := by
    by_cases hk : M.Contains k
    · right
      simp [Profile.sign, Profile.indicator, hk]
    · left
      simp [Profile.sign, Profile.indicator, hk]
  have signedParity (a b s t : Int) (hs : s = 1 ∨ s = -1)
      (ht : t = 1 ∨ t = -1) (hab : Even (a - b)) :
      Even (s * a - t * b) := by
    rcases hab with ⟨k, hk⟩
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact ⟨k, by omega⟩
    · exact ⟨k + b, by omega⟩
    · exact ⟨-k - b, by omega⟩
    · exact ⟨-k, by omega⟩
  cases J with
  | niveauOne S =>
      cases K with
      | niveauOne T =>
          have hPairS :
              profileCharacterPair hp hf chars sigma (.niveauOne S) =
                profileCharacterPair hp hf chars sigma'
                  (.niveauOne (pin.niveauOneTarget S hJ)) := by
            rw [← pin.niveauOneTarget_spec S hJ]
            exact pin.target_pair_eq (.niveauOne S) hJ
          have hPairT :
              profileCharacterPair hp hf chars sigma (.niveauOne T) =
                profileCharacterPair hp hf chars sigma'
                  (.niveauOne (pin.niveauOneTarget T hK)) := by
            rw [← pin.niveauOneTarget_spec T hK]
            exact pin.target_pair_eq (.niveauOne T) hK
          have hRaw := niveauOneCarryEquation_sameParity_of_pair_eq hp hf chars
            sigma sigma' S (pin.niveauOneTarget S hJ) T
              (pin.niveauOneTarget T hK) hPairS hPairT
              (pin.pinnedNiveauOneCarry_spec S hJ)
              (pin.pinnedNiveauOneCarry_spec T hK) (periodicIndex hf i)
          simpa [signedPinnedCarryAt] using signedParity
            (pin.pinnedNiveauOneCarry S hJ (periodicIndex hf i))
            (pin.pinnedNiveauOneCarry T hK (periodicIndex hf i))
            ((Profile.niveauOne S).sign (periodicIndex hf i))
            ((Profile.niveauOne T).sign (periodicIndex hf i))
            (signChoice (.niveauOne S) (periodicIndex hf i))
            (signChoice (.niveauOne T) (periodicIndex hf i)) hRaw
      | niveauTwo T hT =>
          have hPairS :
              profileCharacterPair hp hf chars sigma (.niveauOne S) =
                profileCharacterPair hp hf chars sigma'
                  (.niveauOne (pin.niveauOneTarget S hJ)) := by
            rw [← pin.niveauOneTarget_spec S hJ]
            exact pin.target_pair_eq (.niveauOne S) hJ
          have hPairT :
              profileCharacterPair hp hf chars sigma (.niveauTwo T hT) =
                profileCharacterPair hp hf chars sigma'
                  (.niveauTwo (pin.niveauTwoTarget T hT hK)
                    (pin.niveauTwoTarget_complementary T hT hK)) := by
            rw [← pin.niveauTwoTarget_spec T hT hK]
            exact pin.target_pair_eq (.niveauTwo T hT) hK
          have hRaw := crossNiveauCarryEquation_sameParity_of_pair_eq hp hf chars
            sigma sigma' S (pin.niveauOneTarget S hJ) T
              (pin.niveauTwoTarget T hT hK) hT
              (pin.niveauTwoTarget_complementary T hT hK) hPairS hPairT
              (pin.pinnedNiveauOneCarry_spec S hJ)
              (pin.pinnedNiveauTwoCarry_spec T hT hK) i
          simpa [signedPinnedCarryAt] using signedParity
            (pin.pinnedNiveauOneCarry S hJ (periodicIndex hf i))
            (pin.pinnedNiveauTwoCarry T hT hK i)
            ((Profile.niveauOne S).sign (periodicIndex hf i))
            ((Profile.niveauTwo T hT).sign i)
            (signChoice (.niveauOne S) (periodicIndex hf i))
            (signChoice (.niveauTwo T hT) i) hRaw
  | niveauTwo S hS =>
      cases K with
      | niveauOne T =>
          have hPairS :
              profileCharacterPair hp hf chars sigma (.niveauTwo S hS) =
                profileCharacterPair hp hf chars sigma'
                  (.niveauTwo (pin.niveauTwoTarget S hS hJ)
                    (pin.niveauTwoTarget_complementary S hS hJ)) := by
            rw [← pin.niveauTwoTarget_spec S hS hJ]
            exact pin.target_pair_eq (.niveauTwo S hS) hJ
          have hPairT :
              profileCharacterPair hp hf chars sigma (.niveauOne T) =
                profileCharacterPair hp hf chars sigma'
                  (.niveauOne (pin.niveauOneTarget T hK)) := by
            rw [← pin.niveauOneTarget_spec T hK]
            exact pin.target_pair_eq (.niveauOne T) hK
          have hRaw := crossNiveauCarryEquation_sameParity_of_pair_eq hp hf chars
            sigma sigma' T (pin.niveauOneTarget T hK) S
              (pin.niveauTwoTarget S hS hJ) hS
              (pin.niveauTwoTarget_complementary S hS hJ) hPairT hPairS
              (pin.pinnedNiveauOneCarry_spec T hK)
              (pin.pinnedNiveauTwoCarry_spec S hS hJ) i
          rcases hRaw with ⟨k, hk⟩
          have hRaw' : Even (pin.pinnedNiveauTwoCarry S hS hJ i -
              pin.pinnedNiveauOneCarry T hK (periodicIndex hf i)) :=
            ⟨-k, by omega⟩
          simpa [signedPinnedCarryAt] using signedParity
            (pin.pinnedNiveauTwoCarry S hS hJ i)
            (pin.pinnedNiveauOneCarry T hK (periodicIndex hf i))
            ((Profile.niveauTwo S hS).sign i)
            ((Profile.niveauOne T).sign (periodicIndex hf i))
            (signChoice (.niveauTwo S hS) i)
            (signChoice (.niveauOne T) (periodicIndex hf i)) hRaw'
      | niveauTwo T hT =>
          have hPairS :
              profileCharacterPair hp hf chars sigma (.niveauTwo S hS) =
                profileCharacterPair hp hf chars sigma'
                  (.niveauTwo (pin.niveauTwoTarget S hS hJ)
                    (pin.niveauTwoTarget_complementary S hS hJ)) := by
            rw [← pin.niveauTwoTarget_spec S hS hJ]
            exact pin.target_pair_eq (.niveauTwo S hS) hJ
          have hPairT :
              profileCharacterPair hp hf chars sigma (.niveauTwo T hT) =
                profileCharacterPair hp hf chars sigma'
                  (.niveauTwo (pin.niveauTwoTarget T hT hK)
                    (pin.niveauTwoTarget_complementary T hT hK)) := by
            rw [← pin.niveauTwoTarget_spec T hT hK]
            exact pin.target_pair_eq (.niveauTwo T hT) hK
          have hRaw := niveauTwoCarryEquation_sameParity_of_pair_eq hp hf chars
            sigma sigma' S (pin.niveauTwoTarget S hS hJ) T
              (pin.niveauTwoTarget T hT hK) hS
              (pin.niveauTwoTarget_complementary S hS hJ) hT
              (pin.niveauTwoTarget_complementary T hT hK) hPairS hPairT
              (pin.pinnedNiveauTwoCarry_spec S hS hJ)
              (pin.pinnedNiveauTwoCarry_spec T hT hK) i
          simpa [signedPinnedCarryAt] using signedParity
            (pin.pinnedNiveauTwoCarry S hS hJ i)
            (pin.pinnedNiveauTwoCarry T hT hK i)
            ((Profile.niveauTwo S hS).sign i) ((Profile.niveauTwo T hT).sign i)
            (signChoice (.niveauTwo S hS) i) (signChoice (.niveauTwo T hT) i) hRaw

/-- Outside the unique exceptional carry pair, every signed pinned carry is
in the sharp interval from `-2` to `2`. -/
theorem signedPinnedCarryAt_abs_le_two
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (J : Profile f) (hJ : J ∈ compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod (2 * f)) : |pin.signedPinnedCarryAt J hJ i| ≤ 2 := by
  classical
  cases J with
  | niveauOne S =>
      rcases pin.pinnedNiveauOneCarry_bound_or_exception hp3 S hJ with
        hBound | hExceptional
      · have h := hBound (periodicIndex hf i)
        simpa [signedPinnedCarryAt, abs_mul, Profile.abs_sign] using h
      · exact False.elim (hNotExceptional hExceptional)
  | niveauTwo S hS =>
      have h := pin.pinnedNiveauTwoCarry_abs_le_two hp3 S hS hJ i
      simpa [signedPinnedCarryAt, abs_mul, Profile.abs_sign] using h

/-- If two compatible profiles make the same binary sign choice, then their
signed pinned carries agree at the chosen index, outside the exceptional
case. -/
theorem signedPinnedCarryAt_eq_of_signProduct_eq
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hpOdd : Odd p)
    (hNotExceptional : ¬ ExceptionalCarryPair sigma sigma')
    (J K : Profile f)
    (hJ : J ∈ compatibleProfiles hp hf chars sigma sigma')
    (hK : K ∈ compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod (2 * f))
    (hSign : pin.sourceTargetSignProductAt J hJ i =
      pin.sourceTargetSignProductAt K hK i) :
    pin.signedPinnedCarryAt J hJ i = pin.signedPinnedCarryAt K hK i := by
  have hModJ := pin.signedPinnedCarryAt_mod_relation J hJ i
  have hModK := pin.signedPinnedCarryAt_mod_relation K hK i
  rw [hSign] at hModJ
  rcases hModJ with ⟨a, ha⟩
  rcases hModK with ⟨b, hb⟩
  have hDvd : (p : Int) ∣
      pin.signedPinnedCarryAt J hJ i - pin.signedPinnedCarryAt K hK i := by
    refine ⟨a - b, ?_⟩
    calc
      pin.signedPinnedCarryAt J hJ i - pin.signedPinnedCarryAt K hK i =
          (pin.signedPinnedCarryAt J hJ i -
            ((sigma.periodicU hf i : Int) -
              pin.sourceTargetSignProductAt K hK i *
                (sigma'.periodicU hf i : Int))) -
          (pin.signedPinnedCarryAt K hK i -
            ((sigma.periodicU hf i : Int) -
              pin.sourceTargetSignProductAt K hK i *
                (sigma'.periodicU hf i : Int))) := by ring
      _ = (p : Int) * a - (p : Int) * b := by rw [ha, hb]
      _ = (p : Int) * (a - b) := by ring
  have hEven := pin.signedPinnedCarryAt_sub_even J K hJ hK i
  rcases hEven with ⟨e, he⟩
  have hBoundJ := pin.signedPinnedCarryAt_abs_le_two hp3 hNotExceptional J hJ i
  have hBoundK := pin.signedPinnedCarryAt_abs_le_two hp3 hNotExceptional K hK i
  rcases abs_le.mp hBoundJ with ⟨hJLower, hJUpper⟩
  rcases abs_le.mp hBoundK with ⟨hKLower, hKUpper⟩
  by_cases hpEq : p = 3
  · subst p
    interval_cases hJValue : pin.signedPinnedCarryAt J hJ i <;>
      interval_cases hKValue : pin.signedPinnedCarryAt K hK i
    all_goals norm_num [hJValue, hKValue] at hDvd
    all_goals omega
  · rcases hpOdd with ⟨n, hn⟩
    have hp5 : 5 ≤ p := by omega
    have hAbsDiff :
        |pin.signedPinnedCarryAt J hJ i - pin.signedPinnedCarryAt K hK i| <
          (p : Int) := by
      apply abs_lt.mpr
      constructor <;> omega
    exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hDvd hAbsDiff)

/-- For a fixed index, the values `epsilon_i^J x_i^J` attached by a pinning
to compatible profiles take at most two values.  The conclusion is stated in
the equivalent three-value pigeonhole form. -/
-- KLSposet.Pinning.signedPinnedCarries_atMostTwo formalizes \label{lem:two-values} in poset.tex.
theorem signedPinnedCarries_atMostTwo
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    {hp : 2 ≤ p} {hf : 2 ≤ f} {chars : FundamentalCharacterSystem p f I A}
    {sigma sigma' : PhantomWeight p f} (pin : Pinning hp hf chars sigma sigma')
    (hp3 : 3 ≤ p) (hpOdd : Odd p)
    (J K L : Profile f)
    (hJ : J ∈ compatibleProfiles hp hf chars sigma sigma')
    (hK : K ∈ compatibleProfiles hp hf chars sigma sigma')
    (hL : L ∈ compatibleProfiles hp hf chars sigma sigma')
    (i : ZMod (2 * f)) :
    pin.signedPinnedCarryAt J hJ i = pin.signedPinnedCarryAt K hK i ∨
      pin.signedPinnedCarryAt J hJ i = pin.signedPinnedCarryAt L hL i ∨
      pin.signedPinnedCarryAt K hK i = pin.signedPinnedCarryAt L hL i := by
  by_cases hExceptional : ExceptionalCarryPair sigma sigma'
  · have classify : ∀ (M : Profile f)
        (hM : M ∈ compatibleProfiles hp hf chars sigma sigma'),
        M = .niveauOne Set.univ ∨ M = .niveauOne ∅ := by
      intro M hM
      cases M with
      | niveauOne S =>
          have hPair :
              profileCharacterPair hp hf chars sigma (.niveauOne S) =
                profileCharacterPair hp hf chars sigma'
                  (.niveauOne (pin.niveauOneTarget S hM)) := by
            rw [← pin.niveauOneTarget_spec S hM]
            exact pin.target_pair_eq (.niveauOne S) hM
          rcases hExceptional with ⟨hpEq, hu, hu', ht⟩
          subst p
          rcases niveauOneExceptionalProfiles_of_pair_eq hf chars sigma sigma'
              hu hu' ht S (pin.niveauOneTarget S hM) hPair with hFull | hEmpty'
          · left
            congr
            ext x
            simp [hFull.1 x]
          · right
            congr
            ext x
            simp [hEmpty'.1 x]
      | niveauTwo S hS =>
          have hPair :
              profileCharacterPair hp hf chars sigma (.niveauTwo S hS) =
                profileCharacterPair hp hf chars sigma'
                  (.niveauTwo (pin.niveauTwoTarget S hS hM)
                    (pin.niveauTwoTarget_complementary S hS hM)) := by
            rw [← pin.niveauTwoTarget_spec S hS hM]
            exact pin.target_pair_eq (.niveauTwo S hS) hM
          rcases hExceptional with ⟨hpEq, hu, hu', ht⟩
          subst p
          exact False.elim ((niveauTwoExceptionalProfiles_ne_of_pair_eq hf chars
            sigma sigma' hu hu' ht S (pin.niveauTwoTarget S hS hM) hS
            (pin.niveauTwoTarget_complementary S hS hM)) hPair)
    rcases classify J hJ with hJFull | hJEmpty <;>
      rcases classify K hK with hKFull | hKEmpty <;>
      rcases classify L hL with hLFull | hLEmpty
    all_goals (subst_vars; simp)
  · let eJ := pin.sourceTargetSignProductAt J hJ i
    let eK := pin.sourceTargetSignProductAt K hK i
    let eL := pin.sourceTargetSignProductAt L hL i
    have hJChoice : eJ = 1 ∨ eJ = -1 := by
      cases J with
      | niveauOne S =>
          by_cases hiS : periodicIndex hf i ∈ S <;>
            by_cases hiT : periodicIndex hf i ∈ pin.niveauOneTarget S hJ <;>
              simp [eJ, sourceTargetSignProductAt, Profile.sign, Profile.indicator,
                Profile.Contains, Profile.set, hiS, hiT]
      | niveauTwo S hS =>
          by_cases hiS : i ∈ S <;>
            by_cases hiT : i ∈ pin.niveauTwoTarget S hS hJ <;>
              simp [eJ, sourceTargetSignProductAt, Profile.sign, Profile.indicator,
                Profile.Contains, Profile.set, hiS, hiT]
    have hKChoice : eK = 1 ∨ eK = -1 := by
      cases K with
      | niveauOne S =>
          by_cases hiS : periodicIndex hf i ∈ S <;>
            by_cases hiT : periodicIndex hf i ∈ pin.niveauOneTarget S hK <;>
              simp [eK, sourceTargetSignProductAt, Profile.sign, Profile.indicator,
                Profile.Contains, Profile.set, hiS, hiT]
      | niveauTwo S hS =>
          by_cases hiS : i ∈ S <;>
            by_cases hiT : i ∈ pin.niveauTwoTarget S hS hK <;>
              simp [eK, sourceTargetSignProductAt, Profile.sign, Profile.indicator,
                Profile.Contains, Profile.set, hiS, hiT]
    have hLChoice : eL = 1 ∨ eL = -1 := by
      cases L with
      | niveauOne S =>
          by_cases hiS : periodicIndex hf i ∈ S <;>
            by_cases hiT : periodicIndex hf i ∈ pin.niveauOneTarget S hL <;>
              simp [eL, sourceTargetSignProductAt, Profile.sign, Profile.indicator,
                Profile.Contains, Profile.set, hiS, hiT]
      | niveauTwo S hS =>
          by_cases hiS : i ∈ S <;>
            by_cases hiT : i ∈ pin.niveauTwoTarget S hS hL <;>
              simp [eL, sourceTargetSignProductAt, Profile.sign, Profile.indicator,
                Profile.Contains, Profile.set, hiS, hiT]
    rcases hJChoice with hJPos | hJNeg
    · rcases hKChoice with hKPos | hKNeg
      · exact Or.inl (pin.signedPinnedCarryAt_eq_of_signProduct_eq hp3 hpOdd
          hExceptional J K hJ hK i (by simp [eJ, eK, hJPos, hKPos]))
      · rcases hLChoice with hLPos | hLNeg
        · exact Or.inr (Or.inl (pin.signedPinnedCarryAt_eq_of_signProduct_eq hp3
            hpOdd hExceptional J L hJ hL i
              (by simp [eJ, eL, hJPos, hLPos])))
        · exact Or.inr (Or.inr (pin.signedPinnedCarryAt_eq_of_signProduct_eq hp3
            hpOdd hExceptional K L hK hL i
              (by simp [eK, eL, hKNeg, hLNeg])))
    · rcases hKChoice with hKPos | hKNeg
      · rcases hLChoice with hLPos | hLNeg
        · exact Or.inr (Or.inr (pin.signedPinnedCarryAt_eq_of_signProduct_eq hp3
            hpOdd hExceptional K L hK hL i
              (by simp [eK, eL, hKPos, hLPos])))
        · exact Or.inr (Or.inl (pin.signedPinnedCarryAt_eq_of_signProduct_eq hp3
            hpOdd hExceptional J L hJ hL i
              (by simp [eJ, eL, hJNeg, hLNeg])))
      · exact Or.inl (pin.signedPinnedCarryAt_eq_of_signProduct_eq hp3 hpOdd
          hExceptional J K hJ hK i (by simp [eJ, eK, hJNeg, hKNeg]))

end Pinning

end KLSposet
