import KLSposet.Pinning

set_option autoImplicit false

namespace KLSposet

/-- A left or right character exponent, tagged by its niveau. -/
inductive CharacterExponent (p f : Nat) where
  | niveauOne (value : ZMod (p ^ f - 1))
  | niveauTwo (value : ZMod (p ^ (2 * f) - 1))
deriving DecidableEq

/-- The manuscript's left exponent `L(sigma, J)`. -/
noncomputable def profileLeftExponent {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) : Profile f → CharacterExponent p f
  | .niveauOne J =>
      .niveauOne (sigma.t + niveauOneProfileSum hf sigma J)
  | .niveauTwo J _ =>
      .niveauTwo (liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma J)

/-- The manuscript's right exponent `R(sigma, J)`. -/
noncomputable def profileRightExponent {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) : Profile f → CharacterExponent p f
  | .niveauOne J =>
      .niveauOne (sigma.t + niveauOneProfileSum hf sigma Jᶜ)
  | .niveauTwo J _ =>
      .niveauTwo (liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma Jᶜ)

/-- The determinant exponent `d(sigma) = 2t + sum_i p^{-i} u_i`. -/
noncomputable def determinantExponent {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) : ZMod (p ^ f - 1) :=
  sigma.t + sigma.t + niveauOneProfileSum hf sigma Set.univ

/-- The full niveau-one profile sum is the translation exponent of the
coordinate function. -/
theorem niveauOneProfileSum_univ_eq_translationExponent {p f : Nat}
    (hf : 2 ≤ f) (sigma : PhantomWeight p f) :
    niveauOneProfileSum hf sigma Set.univ =
      translationExponent p f hf (fun i ↦ (sigma.u i : Int)) := by
  symm
  simpa [Profile.indicator, Profile.Contains, Profile.set] using
    translationExponent_niveauOne_indicator hf sigma Set.univ

/-- The operation `mu_j` preserves the full niveau-one profile sum. -/
theorem niveauOneProfileSum_univ_mu {p f : Nat} (hp : 1 ≤ p)
    (hf : 2 ≤ f) (sigma : PhantomWeight p f) (j : ZMod f)
    (valid : sigma.MuValid j) :
    niveauOneProfileSum hf (sigma.mu hf j valid) Set.univ =
      niveauOneProfileSum hf sigma Set.univ := by
  rw [niveauOneProfileSum_univ_eq_translationExponent,
    niveauOneProfileSum_univ_eq_translationExponent]
  have hfun : (fun i ↦ (((sigma.mu hf j valid).u i : Nat) : Int)) =
      (fun i ↦ (sigma.u i : Int)) +
        (fun i ↦ if i = j then -1 else if i = j + 1 then (p : Int) else 0) := by
    funext i
    have hpos : 1 ≤ sigma.u j := by
      have := valid.1
      omega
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
      simp only [PhantomWeight.mu, if_pos, Pi.add_apply]
      rw [Nat.cast_sub hpos, Nat.cast_one]
      ring
    · by_cases hij1 : i = j + 1
      · subst i
        simp [PhantomWeight.mu, hsucc, valid.2]
      · simp [PhantomWeight.mu, hij, hij1]
  rw [hfun, translationExponent_add, PhantomWeight.translationExponent_adjacent]
  norm_num only [Int.cast_neg, Int.cast_one, Int.cast_natCast]
  rw [inversePower_succ p f hp hf j]
  ring

/-- A valid `mu_j` operation preserves the determinant exponent. -/
theorem determinantExponent_mu {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (j : ZMod f) (valid : sigma.MuValid j) :
    determinantExponent hf (sigma.mu hf j valid) = determinantExponent hf sigma := by
  change sigma.t + sigma.t +
      niveauOneProfileSum hf (sigma.mu hf j valid) Set.univ =
    sigma.t + sigma.t + niveauOneProfileSum hf sigma Set.univ
  rw [niveauOneProfileSum_univ_mu hp hf sigma j valid]

/-- The operation `theta_j` adds twice the local inverse power to the full
niveau-one profile sum. -/
theorem niveauOneProfileSum_univ_theta {p f : Nat} (hp : 1 ≤ p)
    (hf : 2 ≤ f) (sigma : PhantomWeight p f) (j : ZMod f)
    (valid : sigma.ThetaValid j) :
    niveauOneProfileSum hf (sigma.theta hf j valid) Set.univ =
      niveauOneProfileSum hf sigma Set.univ +
        2 * inversePower p f hf j := by
  rw [niveauOneProfileSum_univ_eq_translationExponent,
    niveauOneProfileSum_univ_eq_translationExponent]
  have hfun : (fun i ↦ (((sigma.theta hf j valid).u i : Nat) : Int)) =
      (fun i ↦ (sigma.u i : Int)) +
        (fun i ↦ if i = j then 1 else if i = j + 1 then (p : Int) else 0) := by
    funext i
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
      simp [PhantomWeight.theta]
    · by_cases hij1 : i = j + 1
      · subst i
        simp [PhantomWeight.theta, hsucc, valid.2]
      · simp [PhantomWeight.theta, hij, hij1]
  rw [hfun, translationExponent_add, PhantomWeight.translationExponent_adjacent]
  norm_num only [Int.cast_one, Int.cast_natCast]
  rw [inversePower_succ p f hp hf j]
  ring

/-- A valid `theta_j` operation preserves the determinant exponent. -/
theorem determinantExponent_theta {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (j : ZMod f) (valid : sigma.ThetaValid j) :
    determinantExponent hf (sigma.theta hf j valid) = determinantExponent hf sigma := by
  change (sigma.t - inversePower p f hf j) +
        (sigma.t - inversePower p f hf j) +
        niveauOneProfileSum hf (sigma.theta hf j valid) Set.univ =
    sigma.t + sigma.t + niveauOneProfileSum hf sigma Set.univ
  rw [niveauOneProfileSum_univ_theta hp hf sigma j valid]
  ring

/-- The change of the full niveau-one profile sum under `nu_j`. -/
theorem niveauOneProfileSum_univ_nu {p f : Nat} (hp : 1 ≤ p)
    (hf : 2 ≤ f) (sigma : PhantomWeight p f) (j : ZMod f)
    (valid : sigma.NuValid j) :
    niveauOneProfileSum hf (sigma.nu hp hf j valid) Set.univ =
      niveauOneProfileSum hf sigma Set.univ +
        2 * inversePower p f hf j -
          2 * (sigma.u (j + 1) : ZMod (p ^ f - 1)) *
            inversePower p f hf (j + 1) := by
  rw [niveauOneProfileSum_univ_eq_translationExponent,
    niveauOneProfileSum_univ_eq_translationExponent]
  have hfun : (fun i ↦ (((sigma.nu hp hf j valid).u i : Nat) : Int)) =
      (fun i ↦ (sigma.u i : Int)) +
        (fun i ↦ if i = j then 1 else if i = j + 1 then
          (p : Int) - 2 * (sigma.u (j + 1) : Int) else 0) := by
    funext i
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
      simp [PhantomWeight.nu]
    · by_cases hij1 : i = j + 1
      · subst i
        simp only [PhantomWeight.nu, hsucc, if_false, if_pos, Pi.add_apply]
        rw [Nat.cast_sub (sigma.u_le (j + 1))]
        ring
      · simp [PhantomWeight.nu, hij, hij1]
  rw [hfun, translationExponent_add, PhantomWeight.translationExponent_adjacent]
  norm_num only [Int.cast_one, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast]
  rw [show ((p : ZMod (p ^ f - 1)) -
        2 * (sigma.u (j + 1) : ZMod (p ^ f - 1))) *
          inversePower p f hf (j + 1) =
      (p : ZMod (p ^ f - 1)) * inversePower p f hf (j + 1) -
        2 * (sigma.u (j + 1) : ZMod (p ^ f - 1)) *
          inversePower p f hf (j + 1) by ring]
  rw [inversePower_succ p f hp hf j]
  ring

/-- A valid `nu_j` operation preserves the determinant exponent. -/
theorem determinantExponent_nu {p f : Nat} (hp : 1 ≤ p) (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (j : ZMod f) (valid : sigma.NuValid j) :
    determinantExponent hf (sigma.nu hp hf j valid) = determinantExponent hf sigma := by
  change (sigma.t - inversePower p f hf j +
          (sigma.u (j + 1) : ZMod (p ^ f - 1)) *
            inversePower p f hf (j + 1)) +
        (sigma.t - inversePower p f hf j +
          (sigma.u (j + 1) : ZMod (p ^ f - 1)) *
            inversePower p f hf (j + 1)) +
        niveauOneProfileSum hf (sigma.nu hp hf j valid) Set.univ =
    sigma.t + sigma.t + niveauOneProfileSum hf sigma Set.univ
  rw [niveauOneProfileSum_univ_nu hp hf sigma j valid]
  ring

/-- The set `L(sigma)` of all left exponents over profiles of both niveaux. -/
noncomputable def leftExponentSet {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) : Set (CharacterExponent p f) :=
  Set.range (profileLeftExponent hf sigma)

/-- The set `R(sigma)` of all right exponents over profiles of both niveaux. -/
noncomputable def rightExponentSet {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) : Set (CharacterExponent p f) :=
  Set.range (profileRightExponent hf sigma)

/-- Complementing a profile exchanges its left exponent with the original
right exponent. -/
theorem profileLeftExponent_compl {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (J : Profile f) :
    profileLeftExponent hf sigma J.compl = profileRightExponent hf sigma J := by
  cases J <;> simp [profileLeftExponent, profileRightExponent, Profile.compl]

/-- Complementing a profile exchanges its right exponent with the original
left exponent. -/
theorem profileRightExponent_compl {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (J : Profile f) :
    profileRightExponent hf sigma J.compl = profileLeftExponent hf sigma J := by
  cases J <;> simp [profileLeftExponent, profileRightExponent, Profile.compl]

/-- The sets of left and right exponents agree because profiles are closed
under complementation. -/
theorem leftExponentSet_eq_rightExponentSet {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) :
    leftExponentSet hf sigma = rightExponentSet hf sigma := by
  ext x
  constructor
  · rintro ⟨J, rfl⟩
    exact ⟨J.compl, profileRightExponent_compl hf sigma J⟩
  · rintro ⟨J, rfl⟩
    exact ⟨J.compl, profileLeftExponent_compl hf sigma J⟩

/-- Two doubled indices have the same periodic reduction exactly when they
are equal or differ by the half-period. -/
theorem periodicIndex_eq_iff_eq_or_eq_add_half {f : Nat} (hf : 2 ≤ f)
    (i a : ZMod (2 * f)) :
    periodicIndex hf i = periodicIndex hf a ↔ i = a ∨ i = a + f := by
  letI : NeZero (2 * f) := ⟨by omega⟩
  constructor
  · intro hperiodic
    have hzero : periodicIndex hf (i - a) = 0 := by
      rw [periodicIndex_eq_castHom hf (i - a), map_sub,
        ← periodicIndex_eq_castHom hf i, ← periodicIndex_eq_castHom hf a,
        hperiodic]
      simp
    change (((i - a).val : Nat) : ZMod f) = 0 at hzero
    have hdiv : f ∣ (i - a).val :=
      (ZMod.natCast_eq_zero_iff (i - a).val f).mp hzero
    obtain ⟨k, hk⟩ := hdiv
    have hklt : k < 2 := by
      apply Nat.lt_of_mul_lt_mul_left (a := f)
      rw [← hk]
      simpa only [Nat.mul_comm] using ZMod.val_lt (i - a)
    have hkcases : k = 0 ∨ k = 1 := by omega
    rcases hkcases with rfl | rfl
    · left
      have hval : (i - a).val = 0 := by simpa using hk
      have hsub : i - a = 0 := (ZMod.val_eq_zero (i - a)).mp hval
      exact sub_eq_zero.mp hsub
    · right
      have hval : (i - a).val = f := by simpa using hk
      have hsub : i - a = (f : ZMod (2 * f)) := by
        rw [← ZMod.natCast_zmod_val (i - a), hval]
      calc
        i = a + (i - a) := by ring
        _ = a + f := by rw [hsub]
  · rintro (rfl | rfl)
    · rfl
    · exact periodicIndex_add_half hf a

/-- The periodic extension of a subset of `ZMod f` to the doubled cyclic
index set. -/
def periodicIndexSet {f : Nat} (hf : 2 ≤ f) (S : Set (ZMod f)) :
    Set (ZMod (2 * f)) :=
  {i | periodicIndex hf i ∈ S}

/-- Extending a singleton periodically gives its two half-period translates. -/
theorem periodicIndexSet_singleton {f : Nat} (hf : 2 ≤ f)
    (a : ZMod (2 * f)) :
    periodicIndexSet hf {periodicIndex hf a} = {a, a + f} := by
  ext i
  simp only [periodicIndexSet, Set.mem_setOf_eq, Set.mem_singleton_iff,
    Set.mem_insert_iff]
  exact periodicIndex_eq_iff_eq_or_eq_add_half hf i a

/-- Symmetric difference with a niveau-one subset, extended periodically on
niveau two as prescribed by the manuscript. -/
def Profile.periodicSymmDiff {f : Nat} (hf : 2 ≤ f)
    (J : Profile f) (S : Set (ZMod f)) : Profile f :=
  match J with
  | .niveauOne K => .niveauOne (symmDiff K S)
  | .niveauTwo K hK => .niveauTwo (symmDiff K (periodicIndexSet hf S)) (by
      intro i
      simp only [Set.mem_symmDiff, periodicIndexSet, Set.mem_setOf_eq,
        periodicIndex_add_half]
      have hi := hK i
      tauto)

/-- Periodic symmetric difference preserves the niveau of a profile. -/
@[simp]
theorem Profile.niveau_periodicSymmDiff {f : Nat} (hf : 2 ≤ f)
    (J : Profile f) (S : Set (ZMod f)) :
    (J.periodicSymmDiff hf S).niveau = J.niveau := by
  cases J <;> rfl

/-- On niveau one, periodic symmetric difference is ordinary symmetric
difference. -/
@[simp]
theorem Profile.set_periodicSymmDiff_niveauOne {f : Nat} (hf : 2 ≤ f)
    (K S : Set (ZMod f)) :
    (Profile.niveauOne K |>.periodicSymmDiff hf S).set = symmDiff K S := by
  rfl

/-- On niveau two, periodic symmetric difference toggles the full periodic
extension of the niveau-one subset. -/
@[simp]
theorem Profile.set_periodicSymmDiff_niveauTwo {f : Nat} (hf : 2 ≤ f)
    (K : Set (ZMod (2 * f))) (hK : ∀ i, i ∈ K ↔ i + f ∉ K)
    (S : Set (ZMod f)) :
    (Profile.niveauTwo K hK |>.periodicSymmDiff hf S).set =
      symmDiff K (periodicIndexSet hf S) := by
  rfl

/-- The two niveau-two fundamental exponents above one periodic index add to
the canonical `q + 1` lift of the corresponding niveau-one exponent. -/
theorem niveauTwoFundamentalExponent_add_half_eq_lift {p f : Nat}
    (hp : 2 ≤ p) (hf : 2 ≤ f) (a : ZMod (2 * f)) :
    niveauTwoFundamentalExponent p f hf a +
        niveauTwoFundamentalExponent p f hf (a + f) =
      liftQPlusOne p f (inversePower p f hf (periodicIndex hf a)) := by
  have hhalf : (f : ZMod (2 * f)) ≠ 0 := by
    intro hzero
    have hdiv : 2 * f ∣ f :=
      (ZMod.natCast_eq_zero_iff f (2 * f)).mp hzero
    have hle : 2 * f ≤ f := Nat.le_of_dvd (by omega) hdiv
    omega
  have hne : a + f ≠ a := by
    intro h
    apply hhalf
    calc
      (f : ZMod (2 * f)) = (a + f) - a := by ring
      _ = 0 := by rw [h]; simp
  have hfun :
      periodicExtend hf
          (fun i : ZMod f ↦ if i = periodicIndex hf a then (1 : Int) else 0) =
        (fun i : ZMod (2 * f) ↦ if i = a then (1 : Int) else 0) +
          (fun i : ZMod (2 * f) ↦ if i = a + f then (1 : Int) else 0) := by
    funext i
    simp only [periodicExtend, Pi.add_apply]
    by_cases hi : periodicIndex hf i = periodicIndex hf a
    · rcases (periodicIndex_eq_iff_eq_or_eq_add_half hf i a).mp hi with rfl | rfl
      · rw [if_pos rfl]
        simp [Ne.symm hne]
      · rw [if_pos hi]
        simp [hne]
    · have hia : i ≠ a := fun h ↦ hi (h ▸ rfl)
      have hiaf : i ≠ a + f := by
        intro h
        apply hi
        rw [h, periodicIndex_add_half]
      simp [hi, hia, hiaf]
  have hperiodic := translationExponent_periodicExtend hp hf
    (fun i : ZMod f ↦ if i = periodicIndex hf a then (1 : Int) else 0)
  rw [hfun, translationExponent_add,
    PhantomWeight.translationExponent_single,
    PhantomWeight.translationExponent_single,
    PhantomWeight.translationExponent_single] at hperiodic
  simpa [niveauTwoFundamentalExponent] using hperiodic

/-- The canonical exponent lift commutes with multiplication by a natural
scalar. -/
theorem liftQPlusOne_natCast_mul {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f)
    (n : Nat) (x : ZMod (p ^ f - 1)) :
    liftQPlusOne p f ((n : ZMod (p ^ f - 1)) * x) =
      (n : ZMod (p ^ (2 * f) - 1)) * liftQPlusOne p f x := by
  induction n with
  | zero => simp [liftQPlusOne]
  | succ n ih =>
      rw [Nat.cast_succ, add_mul, liftQPlusOne_add hp hf, ih,
        Nat.cast_succ, add_mul]
      simp [add_comm]

/-- The niveau-one row of the manuscript's operation-profile table for
`mu_j`. -/
theorem profileLeftExponent_mu_niveauOne {p f : Nat} (hp : 1 ≤ p)
    (hf : 2 ≤ f) (sigma : PhantomWeight p f) (j : ZMod f)
    (valid : sigma.MuValid j) (J : Set (ZMod f))
    (hj : j ∈ J) (hj1 : j + 1 ∈ J) :
    profileLeftExponent hf (sigma.mu hf j valid) (.niveauOne J) =
      profileLeftExponent hf sigma (.niveauOne J) := by
  have hsum : niveauOneProfileSum hf (sigma.mu hf j valid) J =
      niveauOneProfileSum hf sigma J := by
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
        (fun i : ZMod f ↦
          if i = j then -1 else if i = j + 1 then (p : Int) else 0) := by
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
      PhantomWeight.translationExponent_adjacent]
    norm_num only [Int.cast_neg, Int.cast_one, Int.cast_natCast]
    rw [inversePower_succ p f hp hf j]
    ring
  simp only [profileLeftExponent, CharacterExponent.niveauOne.injEq]
  change sigma.t + niveauOneProfileSum hf (sigma.mu hf j valid) J =
    sigma.t + niveauOneProfileSum hf sigma J
  rw [hsum]

/-- The niveau-one row of the manuscript's operation-profile table for
`theta_j`. -/
theorem profileLeftExponent_theta_niveauOne {p f : Nat}
    (hf : 2 ≤ f) (sigma : PhantomWeight p f) (j : ZMod f)
    (valid : sigma.ThetaValid j) (J : Set (ZMod f))
    (hj : j ∈ J) (hj1 : j + 1 ∉ J) :
    profileLeftExponent hf (sigma.theta hf j valid) (.niveauOne J) =
      profileLeftExponent hf sigma (.niveauOne J) := by
  have hsum : niveauOneProfileSum hf (sigma.theta hf j valid) J =
      niveauOneProfileSum hf sigma J + inversePower p f hf j := by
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
        (fun i : ZMod f ↦ if i = j then 1 else 0) := by
      funext i
      by_cases hij : i = j
      · subst i
        simp [PhantomWeight.theta, Profile.indicator, Profile.Contains,
          Profile.set, hj]
      · by_cases hij1 : i = j + 1
        · subst i
          simp [PhantomWeight.theta, Profile.indicator, Profile.Contains,
            Profile.set, hsucc, hj1, valid.2]
        · simp [PhantomWeight.theta, hij, hij1]
    rw [hfun, translationExponent_add, PhantomWeight.translationExponent_single]
    norm_num
  simp only [profileLeftExponent, CharacterExponent.niveauOne.injEq]
  change (sigma.theta hf j valid).t +
      niveauOneProfileSum hf (sigma.theta hf j valid) J =
    sigma.t + niveauOneProfileSum hf sigma J
  rw [hsum]
  change (sigma.t - inversePower p f hf j) +
      (niveauOneProfileSum hf sigma J + inversePower p f hf j) =
    sigma.t + niveauOneProfileSum hf sigma J
  ring

/-- For the remaining `theta_j` profiles at niveau one, selecting both `j`
and `j + 1` adds the local inverse power to the left exponent. -/
theorem profileLeftExponent_theta_niveauOne_of_mem_mem {p f : Nat}
    (hp : 1 ≤ p) (hf : 2 ≤ f) (sigma : PhantomWeight p f) (j : ZMod f)
    (valid : sigma.ThetaValid j) (J : Set (ZMod f))
    (hj : j ∈ J) (hj1 : j + 1 ∈ J) :
    profileLeftExponent hf (sigma.theta hf j valid) (.niveauOne J) =
      .niveauOne (sigma.t + niveauOneProfileSum hf sigma J +
        inversePower p f hf j) := by
  have hsum : niveauOneProfileSum hf (sigma.theta hf j valid) J =
      niveauOneProfileSum hf sigma J + 2 * inversePower p f hf j := by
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
          if i = j then (1 : Int) else if i = j + 1 then (p : Int) else 0) := by
      funext i
      by_cases hij : i = j
      · subst i
        simp [PhantomWeight.theta, Profile.indicator, Profile.Contains,
          Profile.set, hj]
      · by_cases hij1 : i = j + 1
        · subst i
          simp [PhantomWeight.theta, Profile.indicator, Profile.Contains,
            Profile.set, hsucc, hj1, valid.2]
        · simp [PhantomWeight.theta, hij, hij1]
    rw [hfun, translationExponent_add,
      PhantomWeight.translationExponent_adjacent]
    norm_num only [Int.cast_one, Int.cast_natCast]
    rw [inversePower_succ p f hp hf j]
    ring
  simp only [profileLeftExponent, CharacterExponent.niveauOne.injEq]
  change (sigma.t - inversePower p f hf j) +
      niveauOneProfileSum hf (sigma.theta hf j valid) J =
    sigma.t + niveauOneProfileSum hf sigma J + inversePower p f hf j
  rw [hsum]
  ring

/-- The niveau-one row of the manuscript's operation-profile table for
`nu_j`, with the successor toggled in the comparison profile. -/
theorem profileLeftExponent_nu_niveauOne {p f : Nat} (hp : 1 ≤ p)
    (hf : 2 ≤ f) (sigma : PhantomWeight p f) (j : ZMod f)
    (valid : sigma.NuValid j) (J : Set (ZMod f))
    (hj : j ∈ J) (hj1 : j + 1 ∉ J) :
    profileLeftExponent hf (sigma.nu hp hf j valid) (.niveauOne J) =
      profileLeftExponent hf sigma
        ((Profile.niveauOne J).periodicSymmDiff hf {j + 1}) := by
  have hsumNu : niveauOneProfileSum hf (sigma.nu hp hf j valid) J =
      niveauOneProfileSum hf sigma J + inversePower p f hf j := by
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
          (((sigma.nu hp hf j valid).u i : Nat) : Int)) =
        (fun i : ZMod f ↦ ((Profile.niveauOne J).indicator i : Int) *
          (sigma.u i : Int)) +
        (fun i : ZMod f ↦ if i = j then 1 else 0) := by
      funext i
      by_cases hij : i = j
      · subst i
        simp [PhantomWeight.nu, Profile.indicator, Profile.Contains,
          Profile.set, hj]
      · by_cases hij1 : i = j + 1
        · subst i
          simp [PhantomWeight.nu, Profile.indicator, Profile.Contains,
            Profile.set, hsucc, hj1]
        · simp [PhantomWeight.nu, hij, hij1]
    rw [hfun, translationExponent_add, PhantomWeight.translationExponent_single]
    norm_num
  have hsumToggle :
      niveauOneProfileSum hf sigma (symmDiff J {j + 1}) =
        niveauOneProfileSum hf sigma J +
          (sigma.u (j + 1) : ZMod (p ^ f - 1)) *
            inversePower p f hf (j + 1) := by
    rw [← translationExponent_niveauOne_indicator,
      ← translationExponent_niveauOne_indicator]
    have hfun :
        (fun i : ZMod f ↦
          ((Profile.niveauOne (symmDiff J {j + 1})).indicator i : Int) *
          (sigma.u i : Int)) =
        (fun i : ZMod f ↦ ((Profile.niveauOne J).indicator i : Int) *
          (sigma.u i : Int)) +
        (fun i : ZMod f ↦
          if i = j + 1 then (sigma.u (j + 1) : Int) else 0) := by
      funext i
      by_cases hi : i = j + 1
      · subst i
        simp [Profile.indicator, Profile.Contains, Profile.set,
          Set.mem_symmDiff, hj1]
      · have hiff : i ∈ symmDiff J {j + 1} ↔ i ∈ J := by
          simp [Set.mem_symmDiff, hi]
        have hind :
            (Profile.niveauOne (symmDiff J {j + 1})).indicator i =
              (Profile.niveauOne J).indicator i := by
          simp only [Profile.indicator, Profile.Contains, Profile.set]
          by_cases hiJ : i ∈ J
          · have hiSymm : i ∈ symmDiff J {j + 1} := hiff.mpr hiJ
            simp [hiJ, hiSymm]
          · have hiSymm : i ∉ symmDiff J {j + 1} :=
              fun h ↦ hiJ (hiff.mp h)
            simp [hiJ, hiSymm]
        rw [hind]
        simp [hi]
    rw [hfun, translationExponent_add, PhantomWeight.translationExponent_single]
    norm_num only [Int.cast_natCast]
  simp only [profileLeftExponent, Profile.periodicSymmDiff,
    CharacterExponent.niveauOne.injEq]
  change (sigma.nu hp hf j valid).t +
      niveauOneProfileSum hf (sigma.nu hp hf j valid) J =
    sigma.t + niveauOneProfileSum hf sigma (symmDiff J {j + 1})
  rw [hsumNu, hsumToggle]
  change (sigma.t - inversePower p f hf j +
        (sigma.u (j + 1) : ZMod (p ^ f - 1)) *
          inversePower p f hf (j + 1)) +
      (niveauOneProfileSum hf sigma J + inversePower p f hf j) =
    sigma.t + (niveauOneProfileSum hf sigma J +
      (sigma.u (j + 1) : ZMod (p ^ f - 1)) *
        inversePower p f hf (j + 1))
  ring

/-- The niveau-two row of the manuscript's operation-profile table for
`mu_j`, with `a` choosing either lift of the cyclic index `j`. -/
theorem profileLeftExponent_mu_niveauTwo {p f : Nat} (hp : 1 ≤ p)
    (hf : 2 ≤ f) (sigma : PhantomWeight p f) (a : ZMod (2 * f))
    (valid : sigma.MuValid (periodicIndex hf a))
    (J : Set (ZMod (2 * f))) (hJ : ∀ i, i ∈ J ↔ i + f ∉ J)
    (ha : a ∈ J) (ha1 : a + 1 ∈ J) :
    profileLeftExponent hf (sigma.mu hf (periodicIndex hf a) valid)
        (.niveauTwo J hJ) =
      profileLeftExponent hf sigma (.niveauTwo J hJ) := by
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
  have hsum :
      niveauTwoProfileSum hf
          (sigma.mu hf (periodicIndex hf a) valid) J =
        niveauTwoProfileSum hf sigma J := by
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
        (fun i : ZMod (2 * f) ↦
          if i = a then -1 else if i = a + 1 then (p : Int) else 0) := by
      funext i
      by_cases hi : periodicIndex hf i = periodicIndex hf a
      · rcases (periodicIndex_eq_iff_eq_or_eq_add_half hf i a).mp hi with rfl | rfl
        · simp only [PhantomWeight.periodicU, PhantomWeight.mu, if_pos,
            Pi.add_apply]
          rw [Nat.cast_sub hpos, Nat.cast_one]
          simp [Profile.indicator, Profile.Contains, Profile.set, ha]
          ring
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
          · simp only [PhantomWeight.periodicU, PhantomWeight.mu,
              hperiodicSucc, hsucc, if_false, if_pos, Pi.add_apply]
            simp [Profile.indicator, Profile.Contains, Profile.set, ha1,
              valid.2, hsuccDouble]
          · have hne0 : a + 1 + f ≠ a := by
              intro h
              apply hsucc
              calc
                periodicIndex hf a + 1 = periodicIndex hf (a + 1) :=
                  hperiodicSucc.symm
                _ = periodicIndex hf (a + 1 + f) :=
                  (periodicIndex_add_half hf (a + 1)).symm
                _ = periodicIndex hf a := by rw [h]
            simp [Profile.indicator, Profile.Contains, Profile.set, ha1Half,
              hhalfSelf, hne0]
        · have hia : i ≠ a := fun h ↦ hi (h ▸ rfl)
          have hia1 : i ≠ a + 1 := fun h ↦ hi1 (h ▸ rfl)
          have hi1' : periodicIndex hf i ≠ periodicIndex hf a + 1 := by
            rw [← hperiodicSucc]
            exact hi1
          simp [PhantomWeight.periodicU, PhantomWeight.mu, hi,
            hi1', hia, hia1]
    rw [hfun, translationExponent_add,
      PhantomWeight.translationExponent_adjacent]
    norm_num only [Int.cast_neg, Int.cast_one, Int.cast_natCast]
    rw [inversePower_succ p (2 * f) hp (by omega) a]
    ring
  simp only [profileLeftExponent, CharacterExponent.niveauTwo.injEq]
  change liftQPlusOne p f sigma.t +
      niveauTwoProfileSum hf
        (sigma.mu hf (periodicIndex hf a) valid) J =
    liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma J
  rw [hsum]

/-- The niveau-two row of the manuscript's operation-profile table for
`theta_j`, with `a` choosing either lift of the cyclic index `j`. -/
theorem profileLeftExponent_theta_niveauTwo {p f : Nat} (hp : 2 ≤ p)
    (hf : 2 ≤ f) (sigma : PhantomWeight p f) (a : ZMod (2 * f))
    (valid : sigma.ThetaValid (periodicIndex hf a))
    (J : Set (ZMod (2 * f))) (hJ : ∀ i, i ∈ J ↔ i + f ∉ J)
    (ha : a ∈ J) (ha1 : a + 1 ∉ J) :
    profileLeftExponent hf (sigma.theta hf (periodicIndex hf a) valid)
        (.niveauTwo J hJ) =
      profileLeftExponent hf sigma (.niveauTwo J hJ) := by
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
  have hsum :
      niveauTwoProfileSum hf
          (sigma.theta hf (periodicIndex hf a) valid) J =
        niveauTwoProfileSum hf sigma J +
          liftQPlusOne p f (inversePower p f hf (periodicIndex hf a)) := by
    rw [← translationExponent_niveauTwo_indicator hf
        (sigma.theta hf (periodicIndex hf a) valid) J hJ,
      ← translationExponent_niveauTwo_indicator hf sigma J hJ]
    have hfun :
        (fun i : ZMod (2 * f) ↦
          ((Profile.niveauTwo J hJ).indicator i : Int) *
            (((sigma.theta hf (periodicIndex hf a) valid).periodicU hf i : Nat) : Int)) =
        (fun i : ZMod (2 * f) ↦
          ((Profile.niveauTwo J hJ).indicator i : Int) *
            (sigma.periodicU hf i : Int)) +
        (fun i : ZMod (2 * f) ↦ if i = a then (1 : Int) else 0) +
        (fun i : ZMod (2 * f) ↦
          if i = a + 1 + f then (p : Int) else 0) := by
      funext i
      by_cases hi : periodicIndex hf i = periodicIndex hf a
      · rcases (periodicIndex_eq_iff_eq_or_eq_add_half hf i a).mp hi with rfl | rfl
        · simp [PhantomWeight.periodicU, PhantomWeight.theta,
            Profile.indicator, Profile.Contains, Profile.set, ha,
            haNeSuccHalf]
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
          · simp [PhantomWeight.periodicU, PhantomWeight.theta,
              hperiodicSucc, hsucc, Profile.indicator, Profile.Contains,
              Profile.set, ha1, valid.2, hsuccDouble,
              Ne.symm (hhalfSelf (a + 1))]
          · have hne0 : a + 1 + f ≠ a := by
              intro h
              apply hsucc
              calc
                periodicIndex hf a + 1 = periodicIndex hf (a + 1) :=
                  hperiodicSucc.symm
                _ = periodicIndex hf (a + 1 + f) :=
                  (periodicIndex_add_half hf (a + 1)).symm
                _ = periodicIndex hf a := by rw [h]
            simp [PhantomWeight.periodicU, PhantomWeight.theta,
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
          simp [PhantomWeight.periodicU, PhantomWeight.theta, hi,
            hi1', hia, hia1f]
    rw [hfun, translationExponent_add, translationExponent_add,
      PhantomWeight.translationExponent_single,
      PhantomWeight.translationExponent_single]
    norm_num only [Int.cast_one, Int.cast_natCast]
    have hrec := inversePower_succ p (2 * f) (by omega : 1 ≤ p)
      (by omega) (a + f)
    rw [show a + f + 1 = a + 1 + f by ring] at hrec
    rw [hrec, ← niveauTwoFundamentalExponent_add_half_eq_lift hp hf a]
    simp only [niveauTwoFundamentalExponent]
    ring
  simp only [profileLeftExponent, CharacterExponent.niveauTwo.injEq]
  change liftQPlusOne p f
        (sigma.t - inversePower p f hf (periodicIndex hf a)) +
      niveauTwoProfileSum hf
        (sigma.theta hf (periodicIndex hf a) valid) J =
    liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma J
  rw [hsum, liftQPlusOne_sub hp hf]
  ring

/-- For the remaining `theta_j` profiles at niveau two, selecting consecutive
lifts `a` and `a + 1` adds the difference of the two half-period fundamental
exponents to the left exponent. This is the manuscript's `(1 - q) p^{-j}`. -/
theorem profileLeftExponent_theta_niveauTwo_of_mem_mem {p f : Nat}
    (hp : 2 ≤ p) (hf : 2 ≤ f) (sigma : PhantomWeight p f)
    (a : ZMod (2 * f))
    (valid : sigma.ThetaValid (periodicIndex hf a))
    (J : Set (ZMod (2 * f))) (hJ : ∀ i, i ∈ J ↔ i + f ∉ J)
    (ha : a ∈ J) (ha1 : a + 1 ∈ J) :
    profileLeftExponent hf (sigma.theta hf (periodicIndex hf a) valid)
        (.niveauTwo J hJ) =
      .niveauTwo (liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma J +
        niveauTwoFundamentalExponent p f hf a -
        niveauTwoFundamentalExponent p f hf (a + f)) := by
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
  have hsum :
      niveauTwoProfileSum hf
          (sigma.theta hf (periodicIndex hf a) valid) J =
        niveauTwoProfileSum hf sigma J +
          2 * niveauTwoFundamentalExponent p f hf a := by
    rw [← translationExponent_niveauTwo_indicator hf
        (sigma.theta hf (periodicIndex hf a) valid) J hJ,
      ← translationExponent_niveauTwo_indicator hf sigma J hJ]
    have hfun :
        (fun i : ZMod (2 * f) ↦
          ((Profile.niveauTwo J hJ).indicator i : Int) *
            (((sigma.theta hf (periodicIndex hf a) valid).periodicU hf i : Nat) : Int)) =
        (fun i : ZMod (2 * f) ↦
          ((Profile.niveauTwo J hJ).indicator i : Int) *
            (sigma.periodicU hf i : Int)) +
        (fun i : ZMod (2 * f) ↦
          if i = a then (1 : Int) else if i = a + 1 then (p : Int) else 0) := by
      funext i
      by_cases hi : periodicIndex hf i = periodicIndex hf a
      · rcases (periodicIndex_eq_iff_eq_or_eq_add_half hf i a).mp hi with rfl | rfl
        · simp [PhantomWeight.periodicU, PhantomWeight.theta,
            Profile.indicator, Profile.Contains, Profile.set, ha]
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
          · simp [PhantomWeight.periodicU, PhantomWeight.theta,
              hperiodicSucc, hsucc, Profile.indicator, Profile.Contains,
              Profile.set, ha1, valid.2, hsuccDouble]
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
            simp [PhantomWeight.periodicU, PhantomWeight.theta,
              hi1, hperiodicSucc, hsucc, Profile.indicator,
              Profile.Contains, Profile.set, ha1Half, valid.2, hne0, hne1]
        · have hia : i ≠ a := fun h ↦ hi (h ▸ rfl)
          have hia1 : i ≠ a + 1 := fun h ↦ hi1 (h ▸ rfl)
          have hi1' : periodicIndex hf i ≠ periodicIndex hf a + 1 := by
            rw [← hperiodicSucc]
            exact hi1
          simp [PhantomWeight.periodicU, PhantomWeight.theta, hi,
            hi1', hia, hia1]
    rw [hfun, translationExponent_add,
      PhantomWeight.translationExponent_adjacent]
    norm_num only [Int.cast_one, Int.cast_natCast]
    rw [inversePower_succ p (2 * f) (by omega) (by omega) a]
    simp only [niveauTwoFundamentalExponent]
    ring
  simp only [profileLeftExponent, CharacterExponent.niveauTwo.injEq]
  change liftQPlusOne p f
        (sigma.t - inversePower p f hf (periodicIndex hf a)) +
      niveauTwoProfileSum hf
        (sigma.theta hf (periodicIndex hf a) valid) J =
    liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma J +
      niveauTwoFundamentalExponent p f hf a -
      niveauTwoFundamentalExponent p f hf (a + f)
  rw [hsum, liftQPlusOne_sub hp hf,
    ← niveauTwoFundamentalExponent_add_half_eq_lift hp hf a]
  ring

/-- The niveau-two row of the manuscript's operation-profile table for
`nu_j`, with both doubled lifts of the successor toggled in the comparison
profile. -/
theorem profileLeftExponent_nu_niveauTwo {p f : Nat} (hp : 2 ≤ p)
    (hf : 2 ≤ f) (sigma : PhantomWeight p f) (a : ZMod (2 * f))
    (valid : sigma.NuValid (periodicIndex hf a))
    (J : Set (ZMod (2 * f))) (hJ : ∀ i, i ∈ J ↔ i + f ∉ J)
    (ha : a ∈ J) (ha1 : a + 1 ∉ J) :
    profileLeftExponent hf
        (sigma.nu (by omega) hf (periodicIndex hf a) valid)
        (.niveauTwo J hJ) =
      profileLeftExponent hf sigma
        ((Profile.niveauTwo J hJ).periodicSymmDiff hf
          {periodicIndex hf (a + 1)}) := by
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
  let u1 := sigma.u (periodicIndex hf (a + 1))
  have hsumNu :
      niveauTwoProfileSum hf
          (sigma.nu (by omega) hf (periodicIndex hf a) valid) J =
        niveauTwoProfileSum hf sigma J +
          liftQPlusOne p f (inversePower p f hf (periodicIndex hf a)) -
          2 * (u1 : ZMod (p ^ (2 * f) - 1)) *
            niveauTwoFundamentalExponent p f hf (a + 1 + f) := by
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
          if i = a + 1 + f then (p : Int) - 2 * (u1 : Int) else 0) := by
      funext i
      by_cases hi : periodicIndex hf i = periodicIndex hf a
      · rcases (periodicIndex_eq_iff_eq_or_eq_add_half hf i a).mp hi with rfl | rfl
        · simp [PhantomWeight.periodicU, PhantomWeight.nu,
            Profile.indicator, Profile.Contains, Profile.set, ha,
            haNeSuccHalf]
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
          · simp [PhantomWeight.periodicU, PhantomWeight.nu,
              hperiodicSucc, hsucc, Profile.indicator, Profile.Contains,
              Profile.set, ha1, hsuccDouble, Ne.symm (hhalfSelf (a + 1))]
          · have hne0 : a + 1 + f ≠ a := by
              intro h
              exact haNeSuccHalf h.symm
            have hu1le : u1 ≤ p := sigma.u_le _
            simp only [PhantomWeight.periodicU, PhantomWeight.nu, hi1,
              hperiodicSucc, hsucc, if_false, if_pos, Pi.add_apply]
            rw [← hperiodicSucc]
            rw [Nat.cast_sub hu1le]
            simp [Profile.indicator, Profile.Contains, Profile.set,
              ha1Half, hne0, u1]
            ring
        · have hia : i ≠ a := fun h ↦ hi (h ▸ rfl)
          have hia1f : i ≠ a + 1 + f := by
            intro h
            apply hi1
            rw [h, periodicIndex_add_half]
          have hi1' : periodicIndex hf i ≠ periodicIndex hf a + 1 := by
            rw [← hperiodicSucc]
            exact hi1
          simp [PhantomWeight.periodicU, PhantomWeight.nu, hi,
            hi1', hia, hia1f]
    rw [hfun, translationExponent_add, translationExponent_add,
      PhantomWeight.translationExponent_single,
      PhantomWeight.translationExponent_single]
    norm_num only [Int.cast_one, Int.cast_natCast, Int.cast_sub, Int.cast_mul]
    have hrec := inversePower_succ p (2 * f) (by omega : 1 ≤ p)
      (by omega) (a + f)
    rw [show a + f + 1 = a + 1 + f by ring] at hrec
    let B := translationExponent p (2 * f) (by omega)
      (fun i : ZMod (2 * f) ↦
        ((Profile.niveauTwo J hJ).indicator i : Int) *
          (sigma.periodicU hf i : Int))
    change B + 1 * inversePower p (2 * f) (by omega) a +
        ((p : ZMod (p ^ (2 * f) - 1)) - 2 * u1) *
          inversePower p (2 * f) (by omega) (a + 1 + f) =
      B + liftQPlusOne p f (inversePower p f hf (periodicIndex hf a)) -
        2 * u1 * niveauTwoFundamentalExponent p f hf (a + 1 + f)
    calc
      _ = B + (inversePower p (2 * f) (by omega) a +
            (p : ZMod (p ^ (2 * f) - 1)) *
              inversePower p (2 * f) (by omega) (a + 1 + f)) -
            2 * u1 * inversePower p (2 * f) (by omega) (a + 1 + f) := by ring
      _ = _ := by
        rw [hrec, ← niveauTwoFundamentalExponent_add_half_eq_lift hp hf a]
        rfl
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
        niveauTwoProfileSum hf sigma J +
          (u1 : ZMod (p ^ (2 * f) - 1)) *
            niveauTwoFundamentalExponent p f hf (a + 1) -
          (u1 : ZMod (p ^ (2 * f) - 1)) *
            niveauTwoFundamentalExponent p f hf (a + 1 + f) := by
    rw [← translationExponent_niveauTwo_indicator hf sigma
        (symmDiff J T) hJToggle,
      ← translationExponent_niveauTwo_indicator hf sigma J hJ]
    have hfun :
        (fun i : ZMod (2 * f) ↦
          ((Profile.niveauTwo (symmDiff J T) hJToggle).indicator i : Int) *
            (sigma.periodicU hf i : Int)) =
        (fun i : ZMod (2 * f) ↦
          ((Profile.niveauTwo J hJ).indicator i : Int) *
            (sigma.periodicU hf i : Int)) +
        (fun i : ZMod (2 * f) ↦ if i = a + 1 then (u1 : Int) else 0) +
        (fun i : ZMod (2 * f) ↦
          if i = a + 1 + f then -(u1 : Int) else 0) := by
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
  simp only [profileLeftExponent, Profile.periodicSymmDiff,
    CharacterExponent.niveauTwo.injEq]
  rw [periodicIndexSet_singleton hf (a + 1)]
  rw [show
    (sigma.nu (by omega) hf (periodicIndex hf a) valid).t =
      sigma.t - inversePower p f hf (periodicIndex hf a) +
        (sigma.u (periodicIndex hf a + 1) : ZMod (p ^ f - 1)) *
          inversePower p f hf (periodicIndex hf a + 1) by rfl]
  dsimp [T] at hsumToggle
  change liftQPlusOne p f
        (sigma.t - inversePower p f hf (periodicIndex hf a) +
          (sigma.u (periodicIndex hf a + 1) : ZMod (p ^ f - 1)) *
            inversePower p f hf (periodicIndex hf a + 1)) +
      niveauTwoProfileSum hf
        (sigma.nu (by omega) hf (periodicIndex hf a) valid) J =
    liftQPlusOne p f sigma.t +
      niveauTwoProfileSum hf sigma (symmDiff J {a + 1, a + 1 + f})
  rw [hsumNu, hsumToggle, liftQPlusOne_add hp hf,
    liftQPlusOne_sub hp hf, ← hperiodicSucc,
    liftQPlusOne_natCast_mul hp hf,
    ← niveauTwoFundamentalExponent_add_half_eq_lift hp hf (a + 1)]
  simp only [u1]
  ring

/-- A doubled-index subset and its complement partition the full niveau-two
profile sum. -/
theorem niveauTwoProfileSum_add_compl {p f : Nat} (hf : 2 ≤ f)
    (sigma : PhantomWeight p f) (J : Set (ZMod (2 * f))) :
    niveauTwoProfileSum hf sigma J + niveauTwoProfileSum hf sigma Jᶜ =
      niveauTwoProfileSum hf sigma Set.univ := by
  letI : NeZero (2 * f) := ⟨by omega⟩
  classical
  simp only [niveauTwoProfileSum]
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  simp only [Set.mem_compl_iff, Set.mem_univ, if_true]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ J <;> simp [hi]

/-- The full doubled profile sum is the `(q + 1)`-lift of the full
niveau-one sum. -/
theorem niveauTwoProfileSum_univ_eq_lift {p f : Nat} (hp : 2 ≤ p)
    (hf : 2 ≤ f) (sigma : PhantomWeight p f) :
    niveauTwoProfileSum hf sigma Set.univ =
      liftQPlusOne p f (niveauOneProfileSum hf sigma Set.univ) := by
  have hOne :
      translationExponent p f hf (fun i ↦ (sigma.u i : Int)) =
        niveauOneProfileSum hf sigma Set.univ := by
    simpa [Profile.indicator, Profile.Contains, Profile.set] using
      translationExponent_niveauOne_indicator hf sigma Set.univ
  rw [← hOne, ← translationExponent_periodicExtend hp hf]
  letI : NeZero (2 * f) := ⟨by omega⟩
  classical
  simp only [niveauTwoProfileSum, translationExponent, periodicExtend,
    PhantomWeight.periodicU, niveauTwoFundamentalExponent,
    Finset.sum_filter, Set.mem_univ, if_true]
  apply Finset.sum_congr rfl
  intro i _
  norm_cast

/-- For every profile, the sum of the left and right exponents is the
determinant exponent, lifted by `q + 1` in niveau two. -/
theorem profileExponents_add_eq_determinant {p f : Nat} (hp : 2 ≤ p)
    (hf : 2 ≤ f) (sigma : PhantomWeight p f) (J : Profile f) :
    match J with
    | .niveauOne K =>
        sigma.t + niveauOneProfileSum hf sigma K +
            (sigma.t + niveauOneProfileSum hf sigma Kᶜ) =
          determinantExponent hf sigma
    | .niveauTwo K _ =>
        liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma K +
            (liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma Kᶜ) =
          liftQPlusOne p f (determinantExponent hf sigma) := by
  cases J with
  | niveauOne K =>
      simp only
      calc
        sigma.t + niveauOneProfileSum hf sigma K +
              (sigma.t + niveauOneProfileSum hf sigma Kᶜ) =
            sigma.t + sigma.t +
              (niveauOneProfileSum hf sigma K +
                niveauOneProfileSum hf sigma Kᶜ) := by ring
        _ = sigma.t + sigma.t +
              niveauOneProfileSum hf sigma Set.univ := by
            rw [niveauOneProfileSum_add_compl]
        _ = determinantExponent hf sigma := rfl
  | niveauTwo K hK =>
      simp only
      calc
        liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma K +
              (liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma Kᶜ) =
            liftQPlusOne p f sigma.t + liftQPlusOne p f sigma.t +
              (niveauTwoProfileSum hf sigma K +
                niveauTwoProfileSum hf sigma Kᶜ) := by ring
        _ = liftQPlusOne p f sigma.t + liftQPlusOne p f sigma.t +
              niveauTwoProfileSum hf sigma Set.univ := by
            rw [niveauTwoProfileSum_add_compl]
        _ = liftQPlusOne p f sigma.t + liftQPlusOne p f sigma.t +
              liftQPlusOne p f (niveauOneProfileSum hf sigma Set.univ) := by
            rw [niveauTwoProfileSum_univ_eq_lift hp hf]
        _ = liftQPlusOne p f (determinantExponent hf sigma) := by
            simp only [determinantExponent]
            rw [liftQPlusOne_add hp hf, liftQPlusOne_add hp hf]

/-- With a common determinant, equality of two left exponents is equivalent
to equality of their right exponents. -/
theorem profileLeftExponent_eq_iff_profileRightExponent_eq_of_determinant_eq
    {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight p f)
    (hdet : determinantExponent hf sigma = determinantExponent hf sigma')
    (J K : Profile f) :
    profileLeftExponent hf sigma J = profileLeftExponent hf sigma' K ↔
      profileRightExponent hf sigma J = profileRightExponent hf sigma' K := by
  cases J with
  | niveauOne J =>
      cases K with
      | niveauOne K =>
          simp only [profileLeftExponent, profileRightExponent,
            CharacterExponent.niveauOne.injEq]
          have hs := profileExponents_add_eq_determinant hp hf sigma
            (.niveauOne J)
          have ht := profileExponents_add_eq_determinant hp hf sigma'
            (.niveauOne K)
          constructor
          · intro hleft
            calc
              sigma.t + niveauOneProfileSum hf sigma Jᶜ =
                  determinantExponent hf sigma -
                    (sigma.t + niveauOneProfileSum hf sigma J) := by
                rw [← hs]
                ring
              _ = determinantExponent hf sigma' -
                    (sigma'.t + niveauOneProfileSum hf sigma' K) := by
                rw [hdet, hleft]
              _ = sigma'.t + niveauOneProfileSum hf sigma' Kᶜ := by
                rw [← ht]
                ring
          · intro hright
            calc
              sigma.t + niveauOneProfileSum hf sigma J =
                  determinantExponent hf sigma -
                    (sigma.t + niveauOneProfileSum hf sigma Jᶜ) := by
                rw [← hs]
                ring
              _ = determinantExponent hf sigma' -
                    (sigma'.t + niveauOneProfileSum hf sigma' Kᶜ) := by
                rw [hdet, hright]
              _ = sigma'.t + niveauOneProfileSum hf sigma' K := by
                rw [← ht]
                ring
      | niveauTwo K hK => simp [profileLeftExponent, profileRightExponent]
  | niveauTwo J hJ =>
      cases K with
      | niveauOne K => simp [profileLeftExponent, profileRightExponent]
      | niveauTwo K hK =>
          simp only [profileLeftExponent, profileRightExponent,
            CharacterExponent.niveauTwo.injEq]
          have hs := profileExponents_add_eq_determinant hp hf sigma
            (.niveauTwo J hJ)
          have ht := profileExponents_add_eq_determinant hp hf sigma'
            (.niveauTwo K hK)
          have hdetLift := congrArg (liftQPlusOne p f) hdet
          constructor
          · intro hleft
            calc
              liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma Jᶜ =
                  liftQPlusOne p f (determinantExponent hf sigma) -
                    (liftQPlusOne p f sigma.t +
                      niveauTwoProfileSum hf sigma J) := by
                rw [← hs]
                ring
              _ = liftQPlusOne p f (determinantExponent hf sigma') -
                    (liftQPlusOne p f sigma'.t +
                      niveauTwoProfileSum hf sigma' K) := by
                rw [hdetLift, hleft]
              _ = liftQPlusOne p f sigma'.t +
                    niveauTwoProfileSum hf sigma' Kᶜ := by
                rw [← ht]
                ring
          · intro hright
            calc
              liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma J =
                  liftQPlusOne p f (determinantExponent hf sigma) -
                    (liftQPlusOne p f sigma.t +
                      niveauTwoProfileSum hf sigma Jᶜ) := by
                rw [← hs]
                ring
              _ = liftQPlusOne p f (determinantExponent hf sigma') -
                    (liftQPlusOne p f sigma'.t +
                      niveauTwoProfileSum hf sigma' Kᶜ) := by
                rw [hdetLift, hright]
              _ = liftQPlusOne p f sigma'.t +
                    niveauTwoProfileSum hf sigma' K := by
                rw [← ht]
                ring

/-- Under a common determinant, membership for a profile is equivalent to
membership for its complementary profile. -/
theorem profileLeftExponent_mem_iff_compl_mem_of_determinant_eq
    {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight p f)
    (hdet : determinantExponent hf sigma = determinantExponent hf sigma')
    (J : Profile f) :
    profileLeftExponent hf sigma J ∈ leftExponentSet hf sigma' ↔
      profileLeftExponent hf sigma J.compl ∈ leftExponentSet hf sigma' := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K.compl, ?_⟩
    have hright :=
      (profileLeftExponent_eq_iff_profileRightExponent_eq_of_determinant_eq
        hp hf sigma' sigma hdet.symm K J).mp hK
    simpa only [profileLeftExponent_compl] using hright
  · rintro ⟨K, hK⟩
    refine ⟨K.compl, ?_⟩
    have hright :=
      (profileLeftExponent_eq_iff_profileRightExponent_eq_of_determinant_eq
        hp hf sigma' sigma hdet.symm K J.compl).mp hK
    simpa only [profileLeftExponent_compl, profileRightExponent_compl]
      using hright

/-- With a common determinant, left-exponent-set containment can be checked
on either member of each complementary pair of profiles. -/
theorem leftExponentSet_subset_iff_complementary_choice_of_determinant_eq
    {p f : Nat} (hp : 2 ≤ p) (hf : 2 ≤ f)
    (sigma sigma' : PhantomWeight p f)
    (hdet : determinantExponent hf sigma = determinantExponent hf sigma') :
    leftExponentSet hf sigma ⊆ leftExponentSet hf sigma' ↔
      ∀ J : Profile f,
        profileLeftExponent hf sigma J ∈ leftExponentSet hf sigma' ∨
          profileLeftExponent hf sigma J.compl ∈ leftExponentSet hf sigma' := by
  constructor
  · intro hsub J
    exact Or.inl (hsub ⟨J, rfl⟩)
  · intro hchoice _
    rintro ⟨J, rfl⟩
    rcases hchoice J with hJ | hJcompl
    · exact hJ
    · exact (profileLeftExponent_mem_iff_compl_mem_of_determinant_eq
        hp hf sigma sigma' hdet J).mpr hJcompl

/-- The product of the two characters attached to any profile is the
niveau-one character with exponent `d(sigma)`. -/
theorem profileCharacterPair_mul_eq_determinantCharacter
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 2 ≤ p) (hf : 2 ≤ f) (chars : FundamentalCharacterSystem p f I A)
    (sigma : PhantomWeight p f) (J : Profile f) :
    (profileCharacterPair hp hf chars sigma J).left *
        (profileCharacterPair hp hf chars sigma J).right =
      niveauOneExponentCharacter hp hf chars (determinantExponent hf sigma) := by
  rw [profileCharacterPair_eq_realize_exponents]
  cases J with
  | niveauOne K =>
      simp only [profileCharacterExponents, realizeOrderedCharacterExponents]
      rw [← AddChar.map_add_eq_mul,
        profileExponents_add_eq_determinant hp hf sigma (.niveauOne K)]
  | niveauTwo K hK =>
      simp only [profileCharacterExponents, realizeOrderedCharacterExponents]
      rw [← AddChar.map_add_eq_mul,
        profileExponents_add_eq_determinant hp hf sigma (.niveauTwo K hK),
        ← niveauOneExponentCharacter_eq_niveauTwo_liftQPlusOne]

/-- Containment of semisimple character sets forces equality of determinant
exponents. -/
theorem determinantExponent_eq_of_semisimpleCharacterSet_subset
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 2 ≤ p) (hf : 2 ≤ f) (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f)
    (hsub : semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma') :
    determinantExponent hf sigma = determinantExponent hf sigma' := by
  let J : Profile f := .niveauOne ∅
  have hsource :
      profileCharacterPair hp hf chars sigma J ∈
        semisimpleCharacterSet hp hf chars sigma := ⟨J, rfl⟩
  obtain ⟨K, hK⟩ := hsub hsource
  apply chars.niveauOneExactOrder
  change niveauOneExponentCharacter hp hf chars (determinantExponent hf sigma) =
    niveauOneExponentCharacter hp hf chars (determinantExponent hf sigma')
  calc
    niveauOneExponentCharacter hp hf chars (determinantExponent hf sigma) =
        (profileCharacterPair hp hf chars sigma J).left *
          (profileCharacterPair hp hf chars sigma J).right :=
      (profileCharacterPair_mul_eq_determinantCharacter hp hf chars sigma J).symm
    _ = (profileCharacterPair hp hf chars sigma' K).left *
          (profileCharacterPair hp hf chars sigma' K).right := by rw [hK]
    _ = niveauOneExponentCharacter hp hf chars (determinantExponent hf sigma') :=
      profileCharacterPair_mul_eq_determinantCharacter hp hf chars sigma' K

/-- Equality of determinant exponents together with containment of the left
exponent sets implies containment of semisimple character sets, including for
a critical target. -/
-- KLSposet.semisimpleCharacterSet_subset_of_determinant_eq_of_left_subset formalizes \label{rem:inclusion-critical-rem} in poset.tex.
theorem semisimpleCharacterSet_subset_of_determinant_eq_of_left_subset
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 2 ≤ p) (hf : 2 ≤ f) (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f)
    (hdet : determinantExponent hf sigma = determinantExponent hf sigma')
    (hleft : leftExponentSet hf sigma ⊆ leftExponentSet hf sigma') :
    semisimpleCharacterSet hp hf chars sigma ⊆
      semisimpleCharacterSet hp hf chars sigma' := by
  rintro _ ⟨J, rfl⟩
  have hleftMem : profileLeftExponent hf sigma J ∈ leftExponentSet hf sigma :=
    ⟨J, rfl⟩
  obtain ⟨K, hLK⟩ := hleft hleftMem
  refine ⟨K, ?_⟩
  rw [profileCharacterPair_eq_realize_exponents,
    profileCharacterPair_eq_realize_exponents]
  apply congrArg (realizeOrderedCharacterExponents hp hf chars)
  cases J with
  | niveauOne J =>
      cases K with
      | niveauOne K =>
          simp only [profileLeftExponent, CharacterExponent.niveauOne.injEq] at hLK
          have ht := profileExponents_add_eq_determinant hp hf sigma' (.niveauOne K)
          have hs := profileExponents_add_eq_determinant hp hf sigma (.niveauOne J)
          apply congrArg₂ OrderedCharacterExponents.niveauOne hLK
          calc
            sigma'.t + niveauOneProfileSum hf sigma' Kᶜ =
                determinantExponent hf sigma' -
                  (sigma'.t + niveauOneProfileSum hf sigma' K) := by
              rw [← ht]
              ring
            _ = determinantExponent hf sigma -
                  (sigma.t + niveauOneProfileSum hf sigma J) := by
              rw [← hdet, hLK]
            _ = sigma.t + niveauOneProfileSum hf sigma Jᶜ := by
              rw [← hs]
              ring
      | niveauTwo K hK => simp [profileLeftExponent] at hLK
  | niveauTwo J hJ =>
      cases K with
      | niveauOne K => simp [profileLeftExponent] at hLK
      | niveauTwo K hK =>
          simp only [profileLeftExponent, CharacterExponent.niveauTwo.injEq] at hLK
          have ht := profileExponents_add_eq_determinant hp hf sigma'
            (.niveauTwo K hK)
          have hs := profileExponents_add_eq_determinant hp hf sigma
            (.niveauTwo J hJ)
          have hdetLift := congrArg (liftQPlusOne p f) hdet
          apply congrArg₂ OrderedCharacterExponents.niveauTwo hLK
          calc
            liftQPlusOne p f sigma'.t + niveauTwoProfileSum hf sigma' Kᶜ =
                liftQPlusOne p f (determinantExponent hf sigma') -
                  (liftQPlusOne p f sigma'.t +
                    niveauTwoProfileSum hf sigma' K) := by
              rw [← ht]
              ring
            _ = liftQPlusOne p f (determinantExponent hf sigma) -
                  (liftQPlusOne p f sigma.t +
                    niveauTwoProfileSum hf sigma J) := by
              rw [← hdetLift, hLK]
            _ = liftQPlusOne p f sigma.t +
                  niveauTwoProfileSum hf sigma Jᶜ := by
              rw [← hs]
              ring

/-- Containment in a noncritical target forces containment of the left
exponent sets. -/
-- KLSposet.leftExponentSet_subset_of_semisimpleCharacterSet_subset_of_ne_critical formalizes \label{rem:inclusion-critical-rem} in poset.tex.
theorem leftExponentSet_subset_of_semisimpleCharacterSet_subset_of_ne_critical
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 3 ≤ p) (hf : 2 ≤ f) (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f)
    (hsub : semisimpleCharacterSet (by omega) hf chars sigma ⊆
      semisimpleCharacterSet (by omega) hf chars sigma')
    (hnoncritical : sigma' ≠ PhantomWeight.critical p f sigma'.t) :
    leftExponentSet hf sigma ⊆ leftExponentSet hf sigma' := by
  rintro _ ⟨J, rfl⟩
  have hcompat := mem_compatibleProfiles_of_subset_of_ne_critical hp hf chars
    sigma sigma' hsub hnoncritical J
  obtain ⟨K, hNiveau, hPair⟩ :=
    (mem_compatibleProfiles_iff (by omega) hf chars sigma sigma' J).mp hcompat
  refine ⟨K, ?_⟩
  cases J with
  | niveauOne J =>
      cases K with
      | niveauOne K =>
          have hExp := niveauOneProfileCharacterExponents_eq_of_pair_eq
            (by omega) hf chars sigma sigma' J K hPair
          have hLeft :
              sigma.t + niveauOneProfileSum hf sigma J =
                sigma'.t + niveauOneProfileSum hf sigma' K := by
            have hBoth :
                sigma.t + niveauOneProfileSum hf sigma J =
                    sigma'.t + niveauOneProfileSum hf sigma' K ∧
                  sigma.t + niveauOneProfileSum hf sigma Jᶜ =
                    sigma'.t + niveauOneProfileSum hf sigma' Kᶜ := by
              simpa only [profileCharacterExponents,
                OrderedCharacterExponents.niveauOne.injEq] using hExp
            exact hBoth.1
          simpa only [profileLeftExponent, CharacterExponent.niveauOne.injEq]
            using hLeft.symm
      | niveauTwo K hK => simp [Profile.niveau] at hNiveau
  | niveauTwo J hJ =>
      cases K with
      | niveauOne K => simp [Profile.niveau] at hNiveau
      | niveauTwo K hK =>
          have hExp := niveauTwoProfileCharacterExponents_eq_of_pair_eq
            (by omega) hf chars sigma sigma' J K hJ hK hPair
          have hLeft :
              liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma J =
                liftQPlusOne p f sigma'.t + niveauTwoProfileSum hf sigma' K := by
            have hBoth :
                liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma J =
                    liftQPlusOne p f sigma'.t + niveauTwoProfileSum hf sigma' K ∧
                  liftQPlusOne p f sigma.t + niveauTwoProfileSum hf sigma Jᶜ =
                    liftQPlusOne p f sigma'.t +
                      niveauTwoProfileSum hf sigma' Kᶜ := by
              simpa only [profileCharacterExponents,
                OrderedCharacterExponents.niveauTwo.injEq] using hExp
            exact hBoth.1
          simpa only [profileLeftExponent, CharacterExponent.niveauTwo.injEq]
            using hLeft.symm

/-- For a noncritical target, semisimple character-set containment is
equivalent to equality of determinant exponents together with containment of
left exponent sets. -/
-- KLSposet.semisimpleCharacterSet_subset_iff_determinant_eq_and_left_subset_of_ne_critical formalizes \label{rem:inclusion-critical-rem} in poset.tex.
theorem semisimpleCharacterSet_subset_iff_determinant_eq_and_left_subset_of_ne_critical
    {p f : Nat} {I A : Type*} [Monoid I] [CommGroup A]
    (hp : 3 ≤ p) (hf : 2 ≤ f) (chars : FundamentalCharacterSystem p f I A)
    (sigma sigma' : PhantomWeight p f)
    (hnoncritical : sigma' ≠ PhantomWeight.critical p f sigma'.t) :
    semisimpleCharacterSet (by omega) hf chars sigma ⊆
        semisimpleCharacterSet (by omega) hf chars sigma' ↔
      determinantExponent hf sigma = determinantExponent hf sigma' ∧
        leftExponentSet hf sigma ⊆ leftExponentSet hf sigma' := by
  constructor
  · intro hsub
    exact ⟨determinantExponent_eq_of_semisimpleCharacterSet_subset
        (by omega) hf chars sigma sigma' hsub,
      leftExponentSet_subset_of_semisimpleCharacterSet_subset_of_ne_critical
        hp hf chars sigma sigma' hsub hnoncritical⟩
  · rintro ⟨hdet, hleft⟩
    exact semisimpleCharacterSet_subset_of_determinant_eq_of_left_subset
      (by omega) hf chars sigma sigma' hdet hleft

end KLSposet
