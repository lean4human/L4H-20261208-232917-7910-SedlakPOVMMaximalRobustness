import Target
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

private abbrev PSD {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  @Matrix.PosSemidef (Fin d) ℂ _ Complex.partialOrder _ M

private lemma re_mul_star_self (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [mul_comm, re_mul_star_self]

private lemma posSemidef_of_re_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hH : M.IsHermitian) (hre : ∀ x : Fin d → ℂ, 0 ≤ (star x ⬝ᵥ M.mulVec x).re) :
    PSD M := by
  letI : PartialOrder ℂ := Complex.partialOrder
  unfold PSD
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x => ?_⟩
  have hstar : star (star x ⬝ᵥ M.mulVec x) = star x ⬝ᵥ M.mulVec x := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    have hij := congrFun (congrFun hH.eq i) j
    simp only [Matrix.conjTranspose_apply] at hij
    rw [hij]
    ring
  have him : (star x ⬝ᵥ M.mulVec x).im = 0 := by
    have := congrArg Complex.im hstar
    simp at this
    linarith
  rw [Complex.le_def]
  exact ⟨hre x, by simp [him]⟩

private lemma psd_re_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : PSD M) (x : Fin d → ℂ) :
    0 ≤ (star x ⬝ᵥ M.mulVec x).re := by
  letI : PartialOrder ℂ := Complex.partialOrder
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 x
  rw [Complex.le_def] at h
  exact h.1

private lemma psd_zero {d : ℕ} : PSD (0 : Matrix (Fin d) (Fin d) ℂ) :=
  posSemidef_of_re_nonneg Matrix.isHermitian_zero (fun _ => by simp)

private lemma psd_add {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ} (hA : PSD A) (hB : PSD B) :
    PSD (A + B) := by
  apply posSemidef_of_re_nonneg (hA.1.add hB.1)
  intro x
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  exact add_nonneg (psd_re_nonneg hA x) (psd_re_nonneg hB x)

private lemma psd_smul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hA : PSD A) : PSD (c • A) := by
  apply posSemidef_of_re_nonneg
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.1.eq]
  · intro x
    rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul]
    exact mul_nonneg hc (psd_re_nonneg hA x)

private lemma psd_conjTranspose_mul_self {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    PSD (X.conjTranspose * X) := by
  apply posSemidef_of_re_nonneg
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · intro x
    have h : star x ⬝ᵥ (X.conjTranspose * X).mulVec x = star (X.mulVec x) ⬝ᵥ X.mulVec x := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Pi.star_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
      trans Finset.univ.sum (fun i : Fin d => Finset.univ.sum (fun k : Fin d =>
          Finset.univ.sum (fun j : Fin d => star (x i) * (star (X k i) * X k j * x j))))
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
    rw [h]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    exact Finset.sum_nonneg (fun i _ => by rw [re_star_mul_self]; exact sq_nonneg _)

private lemma psd_trace_re_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : PSD M) :
    0 ≤ (Matrix.trace M).re := by
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  refine Finset.sum_nonneg (fun i _ => ?_)
  have h := psd_re_nonneg hM (Pi.single i 1)
  have heq : star (Pi.single i (1 : ℂ)) ⬝ᵥ M.mulVec (Pi.single i 1) = M i i := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, star_one, one_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [heq] at h
  exact h

private lemma psd_sum {d : ℕ} {α : Type*} (s : Finset α) (f : α → Matrix (Fin d) (Fin d) ℂ)
    (hf : ∀ a ∈ s, PSD (f a)) : PSD (s.sum f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact psd_zero
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact psd_add (hf a (Finset.mem_insert_self a t))
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

private def rankOneMat {d : ℕ} (v : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => v i * star (v j)

private lemma rankOneMat_conjTranspose {d : ℕ} (v : Fin d → ℂ) :
    (rankOneMat v).conjTranspose = rankOneMat v := by
  ext i j
  simp [rankOneMat, Matrix.conjTranspose_apply, mul_comm]

private lemma rankOneMat_isHermitian {d : ℕ} (v : Fin d → ℂ) :
    (rankOneMat v).IsHermitian :=
  rankOneMat_conjTranspose v

private lemma rankOneMat_mul_rankOneMat {d : ℕ} (u v : Fin d → ℂ) :
    rankOneMat u * rankOneMat v =
      (Finset.univ.sum (fun k : Fin d => star (u k) * v k)) •
        (fun i j => u i * star (v j) : Matrix (Fin d) (Fin d) ℂ) := by
  ext i j
  change Finset.univ.sum (fun k : Fin d => (u i * star (u k)) * (v k * star (v j))) =
    (Finset.univ.sum (fun k : Fin d => star (u k) * v k)) * (u i * star (v j))
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => by ring)

private lemma rankOneMat_mul_self {d : ℕ} (v : Fin d → ℂ)
    (hv : Finset.univ.sum (fun k : Fin d => star (v k) * v k) = 1) :
    rankOneMat v * rankOneMat v = rankOneMat v := by
  rw [rankOneMat_mul_rankOneMat, hv, one_smul]
  rfl

private lemma rankOneMat_trace {d : ℕ} (v : Fin d → ℂ)
    (hv : Finset.univ.sum (fun k : Fin d => star (v k) * v k) = 1) :
    Matrix.trace (rankOneMat v) = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, rankOneMat]
  convert hv using 1
  refine Finset.sum_congr rfl (fun k _ => mul_comm _ _)

private lemma quadForm_rankOneMat {d : ℕ} (v x : Fin d → ℂ) :
    star x ⬝ᵥ (rankOneMat v).mulVec x =
      (Finset.univ.sum (fun i : Fin d => star (x i) * v i)) *
      star (Finset.univ.sum (fun i : Fin d => star (x i) * v i)) := by
  simp only [dotProduct, Matrix.mulVec, rankOneMat, Pi.star_apply, star_sum, star_mul',
    star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

private lemma rankOneMat_posSemidef {d : ℕ} (v : Fin d → ℂ) :
    PSD (rankOneMat v) :=
  posSemidef_of_re_nonneg (rankOneMat_isHermitian v) (fun x => by
    rw [quadForm_rankOneMat, re_mul_star_self]; exact sq_nonneg _)

private lemma posSemidef_sub_rankOne {d : ℕ} (v : Fin d → ℂ)
    (hv : Finset.univ.sum (fun k : Fin d => star (v k) * v k) = 1) :
    PSD ((1 : Matrix (Fin d) (Fin d) ℂ) - rankOneMat v) := by
  apply posSemidef_of_re_nonneg
  · exact Matrix.isHermitian_one.sub (rankOneMat_isHermitian v)
  · intro x
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re]
    have h1 : (star x ⬝ᵥ x).re = Finset.univ.sum (fun i : Fin d => ‖x i‖ ^ 2) := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl (fun i _ => re_star_mul_self (x i))
    have h2 : (star x ⬝ᵥ (rankOneMat v).mulVec x).re =
        ‖Finset.univ.sum (fun i : Fin d => star (x i) * v i)‖ ^ 2 := by
      rw [quadForm_rankOneMat, re_mul_star_self]
    rw [h1, h2]
    have hcs : ‖Finset.univ.sum (fun i : Fin d => star (x i) * v i)‖ ^ 2 ≤
        (Finset.univ.sum (fun i : Fin d => ‖x i‖ ^ 2)) *
        (Finset.univ.sum (fun i : Fin d => ‖v i‖ ^ 2)) := by
      calc ‖Finset.univ.sum (fun i : Fin d => star (x i) * v i)‖ ^ 2
          ≤ (Finset.univ.sum (fun i : Fin d => ‖star (x i) * v i‖)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ = (Finset.univ.sum (fun i : Fin d => ‖x i‖ * ‖v i‖)) ^ 2 := by
            congr 1; refine Finset.sum_congr rfl (fun i _ => by rw [norm_mul, norm_star])
        _ ≤ (Finset.univ.sum (fun i : Fin d => ‖x i‖ ^ 2)) *
            (Finset.univ.sum (fun i : Fin d => ‖v i‖ ^ 2)) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hv_norm : Finset.univ.sum (fun i : Fin d => ‖v i‖ ^ 2) = 1 := by
      have hre := congrArg Complex.re hv
      simp only [Complex.re_sum, Complex.one_re] at hre
      rw [← hre]
      refine Finset.sum_congr rfl (fun i _ => (re_star_mul_self (v i)).symm)
    rw [hv_norm, mul_one] at hcs
    linarith

private lemma posSemidef_cauchy_schwarz_rankOne {d : ℕ} {ι : Type} [Fintype ι]
    (u : ι → ℝ) (hu : ∀ j, 0 ≤ u j)
    (ψ : ι → Fin d → ℂ)
    (hsumQ : Finset.univ.sum (fun j : ι => (u j : ℂ) • rankOneMat (ψ j)) = 1)
    (φ : Fin d → ℂ) :
    PSD ((Finset.univ.sum (fun j : ι => u j) : ℝ) •
      Finset.univ.sum (fun j : ι => (u j : ℂ) • (rankOneMat (ψ j) * rankOneMat φ * rankOneMat (ψ j))) -
      rankOneMat φ) := by
  have hH : ((Finset.univ.sum (fun j : ι => u j) : ℝ) •
      Finset.univ.sum (fun j : ι => (u j : ℂ) • (rankOneMat (ψ j) * rankOneMat φ * rankOneMat (ψ j))) -
      rankOneMat φ).IsHermitian := by
    apply Matrix.IsHermitian.sub _ (rankOneMat_isHermitian φ)
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_sum]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      rankOneMat_conjTranspose, rankOneMat_conjTranspose, Matrix.mul_assoc]
  apply posSemidef_of_re_nonneg hH
  intro x
  simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  have hterm : ∀ j : ι,
      (star x ⬝ᵥ (rankOneMat (ψ j) * rankOneMat φ * rankOneMat (ψ j)).mulVec x).re =
      ‖(Finset.univ.sum (fun i : Fin d => star (x i) * ψ j i)) *
        (Finset.univ.sum (fun i : Fin d => star (ψ j i) * φ i))‖ ^ 2 := by
    intro j
    have hmul : rankOneMat (ψ j) * rankOneMat φ * rankOneMat (ψ j) =
        ((Finset.univ.sum (fun i : Fin d => star (ψ j i) * φ i)) *
          (Finset.univ.sum (fun i : Fin d => star (φ i) * ψ j i))) • rankOneMat (ψ j) := by
      rw [rankOneMat_mul_rankOneMat]
      ext a b
      change Finset.univ.sum (fun k : Fin d =>
          ((Finset.univ.sum (fun i : Fin d => star (ψ j i) * φ i)) * (ψ j a * star (φ k))) *
            (ψ j k * star (ψ j b))) =
        ((Finset.univ.sum (fun i : Fin d => star (ψ j i) * φ i)) *
          (Finset.univ.sum (fun i : Fin d => star (φ i) * ψ j i))) * (ψ j a * star (ψ j b))
      have hlhs : Finset.univ.sum (fun k : Fin d =>
          ((Finset.univ.sum (fun i : Fin d => star (ψ j i) * φ i)) * (ψ j a * star (φ k))) *
            (ψ j k * star (ψ j b))) =
          (Finset.univ.sum (fun i : Fin d => star (ψ j i) * φ i)) *
            Finset.univ.sum (fun k : Fin d => (star (φ k) * ψ j k) * (ψ j a * star (ψ j b))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => by ring)
      rw [hlhs, mul_assoc, ← Finset.sum_mul]
    rw [hmul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, quadForm_rankOneMat]
    have hconj : Finset.univ.sum (fun i : Fin d => star (φ i) * ψ j i) =
        star (Finset.univ.sum (fun i : Fin d => star (ψ j i) * φ i)) := by
      simp only [star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    rw [hconj]
    have hprod : ((Finset.univ.sum (fun i : Fin d => star (ψ j i) * φ i)) *
          star (Finset.univ.sum (fun i : Fin d => star (ψ j i) * φ i))) *
        ((Finset.univ.sum (fun i : Fin d => star (x i) * ψ j i)) *
          star (Finset.univ.sum (fun i : Fin d => star (x i) * ψ j i))) =
        ((Finset.univ.sum (fun i : Fin d => star (x i) * ψ j i)) *
          (Finset.univ.sum (fun i : Fin d => star (ψ j i) * φ i))) *
        star ((Finset.univ.sum (fun i : Fin d => star (x i) * ψ j i)) *
          (Finset.univ.sum (fun i : Fin d => star (ψ j i) * φ i))) := by
      rw [star_mul']; ring
    rw [hprod, re_mul_star_self]
  have hLHS : (star x ⬝ᵥ ((Finset.univ.sum (fun j : ι => u j) : ℝ) •
      Finset.univ.sum (fun j : ι => (u j : ℂ) •
        (rankOneMat (ψ j) * rankOneMat φ * rankOneMat (ψ j)))).mulVec x).re =
      (Finset.univ.sum (fun j : ι => u j)) *
      (Finset.univ.sum (fun j : ι => u j *
        ‖(Finset.univ.sum (fun i : Fin d => star (x i) * ψ j i)) *
          (Finset.univ.sum (fun i : Fin d => star (ψ j i) * φ i))‖ ^ 2)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul]
    congr 1
    simp only [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    refine Finset.sum_congr rfl (fun j _ => by rw [hterm j])
  have hRHS : (star x ⬝ᵥ (rankOneMat φ).mulVec x).re =
      ‖Finset.univ.sum (fun i : Fin d => star (x i) * φ i)‖ ^ 2 := by
    rw [quadForm_rankOneMat, re_mul_star_self]
  have hsum_id : Finset.univ.sum (fun j : ι => (u j : ℂ) *
      ((Finset.univ.sum (fun i : Fin d => star (x i) * ψ j i)) *
        (Finset.univ.sum (fun i : Fin d => star (ψ j i) * φ i)))) =
      Finset.univ.sum (fun i : Fin d => star (x i) * φ i) := by
    have hdot : star x ⬝ᵥ (Finset.univ.sum (fun j : ι => (u j : ℂ) • rankOneMat (ψ j))).mulVec φ =
        star x ⬝ᵥ φ := by
      rw [hsumQ, Matrix.one_mulVec]
    have hdot' : Finset.univ.sum (fun i : Fin d => star (x i) * φ i) = star x ⬝ᵥ φ := rfl
    rw [hdot', ← hdot]
    simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    simp only [dotProduct, Matrix.mulVec, rankOneMat, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => by ring))
  rw [hLHS, hRHS, ← hsum_id]
  have hcs : ‖Finset.univ.sum (fun j : ι => (u j : ℂ) *
        ((Finset.univ.sum (fun i : Fin d => star (x i) * ψ j i)) *
          (Finset.univ.sum (fun i : Fin d => star (ψ j i) * φ i))))‖ ^ 2 ≤
      (Finset.univ.sum (fun j : ι => (Real.sqrt (u j)) ^ 2)) *
      (Finset.univ.sum (fun j : ι => (Real.sqrt (u j) *
        ‖(Finset.univ.sum (fun i : Fin d => star (x i) * ψ j i)) *
          (Finset.univ.sum (fun i : Fin d => star (ψ j i) * φ i))‖) ^ 2)) := by
    calc ‖Finset.univ.sum (fun j : ι => (u j : ℂ) *
            ((Finset.univ.sum (fun i : Fin d => star (x i) * ψ j i)) *
              (Finset.univ.sum (fun i : Fin d => star (ψ j i) * φ i))))‖ ^ 2
        ≤ (Finset.univ.sum (fun j : ι => ‖(u j : ℂ) *
            ((Finset.univ.sum (fun i : Fin d => star (x i) * ψ j i)) *
              (Finset.univ.sum (fun i : Fin d => star (ψ j i) * φ i)))‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ = (Finset.univ.sum (fun j : ι => Real.sqrt (u j) *
            (Real.sqrt (u j) *
              ‖(Finset.univ.sum (fun i : Fin d => star (x i) * ψ j i)) *
                (Finset.univ.sum (fun i : Fin d => star (ψ j i) * φ i))‖))) ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hu j), ← mul_assoc,
            Real.mul_self_sqrt (hu j)]
      _ ≤ (Finset.univ.sum (fun j : ι => (Real.sqrt (u j)) ^ 2)) *
          (Finset.univ.sum (fun j : ι => (Real.sqrt (u j) *
            ‖(Finset.univ.sum (fun i : Fin d => star (x i) * ψ j i)) *
              (Finset.univ.sum (fun i : Fin d => star (ψ j i) * φ i))‖) ^ 2)) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hs1 : Finset.univ.sum (fun j : ι => (Real.sqrt (u j)) ^ 2) =
      Finset.univ.sum (fun j : ι => u j) :=
    Finset.sum_congr rfl (fun j _ => Real.sq_sqrt (hu j))
  have hs2 : Finset.univ.sum (fun j : ι => (Real.sqrt (u j) *
        ‖(Finset.univ.sum (fun i : Fin d => star (x i) * ψ j i)) *
          (Finset.univ.sum (fun i : Fin d => star (ψ j i) * φ i))‖) ^ 2) =
      Finset.univ.sum (fun j : ι => u j *
        ‖(Finset.univ.sum (fun i : Fin d => star (x i) * ψ j i)) *
          (Finset.univ.sum (fun i : Fin d => star (ψ j i) * φ i))‖ ^ 2) :=
    Finset.sum_congr rfl (fun j _ => by rw [mul_pow, Real.sq_sqrt (hu j)])
  rw [hs1, hs2] at hcs
  linarith

private lemma spectral_rankOne_decomp {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : PSD M) :
    ∃ (w : Fin d → ℝ) (v : Fin d → Fin d → ℂ),
      (∀ k, 0 ≤ w k) ∧
      (∀ k, Finset.univ.sum (fun i : Fin d => star (v k i) * v k i) = 1) ∧
      M = Finset.univ.sum (fun k : Fin d => (w k : ℂ) • rankOneMat (v k)) := by
  letI : PartialOrder ℂ := Complex.partialOrder
  let hH : M.IsHermitian := hM.isHermitian
  let U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  refine ⟨hH.eigenvalues, fun k i => U i k, fun k => hM.eigenvalues_nonneg k, ?_, ?_⟩
  · intro k
    have hUU : U.conjTranspose * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hkk := congrFun (congrFun hUU k) k
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hkk
  · have hspec := hH.spectral_theorem
    ext i j
    have hij := congrFun (congrFun hspec i) j
    rw [hij]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rankOneMat, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal]
    have hstarU : (star (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)) = U.conjTranspose := rfl
    rw [hstarU]
    simp only [Matrix.conjTranspose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    refine Finset.sum_congr rfl (fun k _ => by ring)

private lemma rankOne_joint_povm {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    (hd : 0 < d)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (φ : ι → Fin d → ℂ) (hφ : ∀ i, Finset.univ.sum (fun k : Fin d => star (φ i k) * φ i k) = 1)
    (hsumA : Finset.univ.sum (fun i : ι => (w i : ℂ) • rankOneMat (φ i)) = 1)
    (u : κ → ℝ) (hu : ∀ j, 0 ≤ u j)
    (ψ : κ → Fin d → ℂ) (hψ : ∀ j, Finset.univ.sum (fun k : Fin d => star (ψ j k) * ψ j k) = 1)
    (hsumB : Finset.univ.sum (fun j : κ => (u j : ℂ) • rankOneMat (ψ j)) = 1) :
    ∃ G : ι × κ → Matrix (Fin d) (Fin d) ℂ,
      (∀ p, PSD (G p)) ∧
      Finset.univ.sum (fun p : ι × κ => G p) = 1 ∧
      (∀ i, PSD (Finset.univ.sum (fun j : κ => G (i, j)) -
        ((1 + 1 / Real.sqrt (d : ℝ)) / 2 : ℝ) • ((w i : ℂ) • rankOneMat (φ i)))) ∧
      (∀ j, PSD (Finset.univ.sum (fun i : ι => G (i, j)) -
        ((1 + 1 / Real.sqrt (d : ℝ)) / 2 : ℝ) • ((u j : ℂ) • rankOneMat (ψ j)))) := by
  letI : PartialOrder ℂ := Complex.partialOrder
  let sd : ℝ := Real.sqrt (d : ℝ)
  have hsd_pos : 0 < sd := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hsd_sq : sd ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  let c0 : ℝ := 1 / (4 * ((d : ℝ) + sd))
  have hc0_pos : 0 < c0 := by
    have : 0 < (d : ℝ) + sd := by positivity
    positivity
  let G : ι × κ → Matrix (Fin d) (Fin d) ℂ := fun p =>
    let P := rankOneMat (φ p.1)
    let Q := rankOneMat (ψ p.2)
    let X := P + (sd : ℂ) • (P * Q)
    let Y := Q + (sd : ℂ) • (Q * P)
    (c0 * w p.1 * u p.2 : ℝ) • (X.conjTranspose * X + Y.conjTranspose * Y)
  have hG_expand : ∀ i j,
      G (i, j) = (c0 : ℝ) • (
        (u j : ℝ) • ((w i : ℂ) • rankOneMat (φ i)) +
        (w i : ℝ) • ((u j : ℂ) • rankOneMat (ψ j)) +
        (2 * sd : ℝ) • (((w i : ℂ) • rankOneMat (φ i)) * ((u j : ℂ) • rankOneMat (ψ j)) +
          ((u j : ℂ) • rankOneMat (ψ j)) * ((w i : ℂ) • rankOneMat (φ i))) +
        (d : ℝ) • ((w i * u j : ℂ) • (rankOneMat (φ i) * rankOneMat (ψ j) * rankOneMat (φ i)) +
          (w i * u j : ℂ) • (rankOneMat (ψ j) * rankOneMat (φ i) * rankOneMat (ψ j)))) := by
    intro i j
    set P := rankOneMat (φ i)
    set Q := rankOneMat (ψ j)
    have hPH : P.conjTranspose = P := rankOneMat_conjTranspose (φ i)
    have hQH : Q.conjTranspose = Q := rankOneMat_conjTranspose (ψ j)
    have hPP : P * P = P := rankOneMat_mul_self (φ i) (hφ i)
    have hQQ : Q * Q = Q := rankOneMat_mul_self (ψ j) (hψ j)
    have hX : (P + (sd : ℂ) • (P * Q)).conjTranspose * (P + (sd : ℂ) • (P * Q)) =
        P + (sd : ℂ) • (P * Q + Q * P) + ((d : ℝ) : ℂ) • (Q * P * Q) := by
      have hPQ : Q * P * (P * Q) = Q * P * Q := by
        rw [Matrix.mul_assoc Q P (P * Q), ← Matrix.mul_assoc P P Q, hPP, ← Matrix.mul_assoc]
      have hPPQ : P * (P * Q) = P * Q := by rw [← Matrix.mul_assoc, hPP]
      have hQPP : Q * P * P = Q * P := by rw [Matrix.mul_assoc, hPP]
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, Matrix.conjTranspose_mul, hPH, hQH,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
        hPP, hPPQ, hQPP, hPQ, smul_smul]
      have hsd2 : (sd : ℂ) * (sd : ℂ) = ((d : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, hsd_sq]
      rw [hsd2, smul_add]
      abel
    have hY : (Q + (sd : ℂ) • (Q * P)).conjTranspose * (Q + (sd : ℂ) • (Q * P)) =
        Q + (sd : ℂ) • (Q * P + P * Q) + ((d : ℝ) : ℂ) • (P * Q * P) := by
      have hQP : P * Q * (Q * P) = P * Q * P := by
        rw [Matrix.mul_assoc P Q (Q * P), ← Matrix.mul_assoc Q Q P, hQQ, ← Matrix.mul_assoc]
      have hQQP : Q * (Q * P) = Q * P := by rw [← Matrix.mul_assoc, hQQ]
      have hPQQ : P * Q * Q = P * Q := by rw [Matrix.mul_assoc, hQQ]
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, Matrix.conjTranspose_mul, hPH, hQH,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
        hQQ, hQQP, hPQQ, hQP, smul_smul]
      have hsd2 : (sd : ℂ) * (sd : ℂ) = ((d : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, hsd_sq]
      rw [hsd2, smul_add]
      abel
    change (c0 * w i * u j : ℝ) •
      ((P + (sd : ℂ) • (P * Q)).conjTranspose * (P + (sd : ℂ) • (P * Q)) +
       (Q + (sd : ℂ) • (Q * P)).conjTranspose * (Q + (sd : ℂ) • (Q * P))) = _
    rw [hX, hY]
    have hmul_sc : ∀ M N : Matrix (Fin d) (Fin d) ℂ,
        ((w i : ℂ) • M) * ((u j : ℂ) • N) = ((w i : ℂ) * (u j : ℂ)) • (M * N) := by
      intro M N; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hmul_sc' : ∀ M N : Matrix (Fin d) (Fin d) ℂ,
        ((u j : ℂ) • M) * ((w i : ℂ) • N) = ((w i : ℂ) * (u j : ℂ)) • (M * N) := by
      intro M N; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
    rw [hmul_sc, hmul_sc']
    ext a b
    simp only [Matrix.smul_apply, Matrix.add_apply, Complex.real_smul,
      smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hsum_w : Finset.univ.sum (fun i : ι => w i) = (d : ℝ) := by
    have htr := congrArg Matrix.trace hsumA
    rw [Matrix.trace_sum, Matrix.trace_one, Fintype.card_fin] at htr
    have hre := congrArg Complex.re htr
    simp only [Complex.re_sum, Complex.natCast_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.trace_smul, rankOneMat_trace (φ i) (hφ i), smul_eq_mul, mul_one, Complex.ofReal_re]
  have hsum_u : Finset.univ.sum (fun j : κ => u j) = (d : ℝ) := by
    have htr := congrArg Matrix.trace hsumB
    rw [Matrix.trace_sum, Matrix.trace_one, Fintype.card_fin] at htr
    have hre := congrArg Complex.re htr
    simp only [Complex.re_sum, Complex.natCast_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Matrix.trace_smul, rankOneMat_trace (ψ j) (hψ j), smul_eq_mul, mul_one, Complex.ofReal_re]
  have hG_margA : ∀ i,
      Finset.univ.sum (fun j : κ => G (i, j)) =
      (c0 : ℝ) • (
        (2 * (d : ℝ) + 4 * sd : ℝ) • ((w i : ℂ) • rankOneMat (φ i)) +
        (w i : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
        (d : ℝ) • ((w i : ℝ) • Finset.univ.sum (fun j : κ =>
          (u j : ℂ) • (rankOneMat (ψ j) * rankOneMat (φ i) * rankOneMat (ψ j))))) := by
    intro i
    simp_rw [hG_expand, ← Finset.smul_sum]
    congr 1
    simp only [Finset.sum_add_distrib, ← Finset.smul_sum]
    have h1 : Finset.univ.sum (fun j : κ => (u j : ℝ) • ((w i : ℂ) • rankOneMat (φ i))) =
        (d : ℝ) • ((w i : ℂ) • rankOneMat (φ i)) := by
      rw [← Finset.sum_smul, hsum_u]

    have h3 : Finset.univ.sum (fun j : κ =>
          ((w i : ℂ) • rankOneMat (φ i)) * ((u j : ℂ) • rankOneMat (ψ j))) +
        Finset.univ.sum (fun j : κ =>
          ((u j : ℂ) • rankOneMat (ψ j)) * ((w i : ℂ) • rankOneMat (φ i))) =
        (2 : ℝ) • ((w i : ℂ) • rankOneMat (φ i)) := by
      rw [← Matrix.mul_sum, ← Matrix.sum_mul, hsumB, Matrix.mul_one, Matrix.one_mul]
      ext a b; simp [Complex.real_smul]; ring
    have h4 : Finset.univ.sum (fun j : κ =>
          (w i * u j : ℂ) • (rankOneMat (φ i) * rankOneMat (ψ j) * rankOneMat (φ i))) =
        ((w i : ℂ) • rankOneMat (φ i)) := by
      have hfactor : ∀ j : κ,
          (w i * u j : ℂ) • (rankOneMat (φ i) * rankOneMat (ψ j) * rankOneMat (φ i)) =
          ((w i : ℂ) • rankOneMat (φ i)) * ((u j : ℂ) • rankOneMat (ψ j)) * rankOneMat (φ i) := by
        intro j
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
      simp_rw [hfactor, ← Matrix.sum_mul, ← Matrix.mul_sum, hsumB, Matrix.mul_one,
        Matrix.smul_mul, rankOneMat_mul_self (φ i) (hφ i)]
    have h5 : Finset.univ.sum (fun j : κ =>
          (w i * u j : ℂ) • (rankOneMat (ψ j) * rankOneMat (φ i) * rankOneMat (ψ j))) =
        (w i : ℝ) • Finset.univ.sum (fun j : κ =>
          (u j : ℂ) • (rankOneMat (ψ j) * rankOneMat (φ i) * rankOneMat (ψ j))) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ext a b
      simp [Complex.real_smul, mul_assoc]
    rw [h1, h3, h4, h5, hsumB]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hG_margB : ∀ j,
      Finset.univ.sum (fun i : ι => G (i, j)) =
      (c0 : ℝ) • (
        (2 * (d : ℝ) + 4 * sd : ℝ) • ((u j : ℂ) • rankOneMat (ψ j)) +
        (u j : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
        (d : ℝ) • ((u j : ℝ) • Finset.univ.sum (fun i : ι =>
          (w i : ℂ) • (rankOneMat (φ i) * rankOneMat (ψ j) * rankOneMat (φ i))))) := by
    intro j
    simp_rw [hG_expand, ← Finset.smul_sum]
    congr 1
    simp only [Finset.sum_add_distrib, ← Finset.smul_sum]

    have h2 : Finset.univ.sum (fun i : ι => (w i : ℝ) • ((u j : ℂ) • rankOneMat (ψ j))) =
        (d : ℝ) • ((u j : ℂ) • rankOneMat (ψ j)) := by
      rw [← Finset.sum_smul, hsum_w]
    have h3 : Finset.univ.sum (fun i : ι =>
          ((w i : ℂ) • rankOneMat (φ i)) * ((u j : ℂ) • rankOneMat (ψ j))) +
        Finset.univ.sum (fun i : ι =>
          ((u j : ℂ) • rankOneMat (ψ j)) * ((w i : ℂ) • rankOneMat (φ i))) =
        (2 : ℝ) • ((u j : ℂ) • rankOneMat (ψ j)) := by
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, hsumA, Matrix.one_mul, Matrix.mul_one]
      ext a b; simp [Complex.real_smul]; ring
    have h4 : Finset.univ.sum (fun i : ι =>
          (w i * u j : ℂ) • (rankOneMat (ψ j) * rankOneMat (φ i) * rankOneMat (ψ j))) =
        ((u j : ℂ) • rankOneMat (ψ j)) := by
      have hfactor : ∀ i : ι,
          (w i * u j : ℂ) • (rankOneMat (ψ j) * rankOneMat (φ i) * rankOneMat (ψ j)) =
          ((u j : ℂ) • rankOneMat (ψ j)) * ((w i : ℂ) • rankOneMat (φ i)) * rankOneMat (ψ j) := by
        intro i
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul, mul_comm]
      simp_rw [hfactor, ← Matrix.sum_mul, ← Matrix.mul_sum, hsumA, Matrix.mul_one,
        Matrix.smul_mul, rankOneMat_mul_self (ψ j) (hψ j)]
    have h5 : Finset.univ.sum (fun i : ι =>
          (w i * u j : ℂ) • (rankOneMat (φ i) * rankOneMat (ψ j) * rankOneMat (φ i))) =
        (u j : ℝ) • Finset.univ.sum (fun i : ι =>
          (w i : ℂ) • (rankOneMat (φ i) * rankOneMat (ψ j) * rankOneMat (φ i))) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ext a b
      simp [Complex.real_smul]
      ring
    rw [h2, h3, h4, h5, hsumA]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro p
    have hcoef : 0 ≤ c0 * w p.1 * u p.2 := mul_nonneg (mul_nonneg hc0_pos.le (hw p.1)) (hu p.2)
    exact psd_smul hcoef (psd_add (psd_conjTranspose_mul_self _) (psd_conjTranspose_mul_self _))
  · rw [Fintype.sum_prod_type]
    simp_rw [hG_margA, ← Finset.smul_sum]
    simp only [Finset.sum_add_distrib, ← Finset.smul_sum]
    have hs1 : Finset.univ.sum (fun i : ι => (w i : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
        (d : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [← Finset.sum_smul, hsum_w]
    have hs2 : Finset.univ.sum (fun i : ι => (w i : ℝ) • Finset.univ.sum (fun j : κ =>
          (u j : ℂ) • (rankOneMat (ψ j) * rankOneMat (φ i) * rankOneMat (ψ j)))) = 1 := by
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ j : κ,
          Finset.univ.sum (fun i : ι => (w i : ℝ) •
            ((u j : ℂ) • (rankOneMat (ψ j) * rankOneMat (φ i) * rankOneMat (ψ j)))) =
          (u j : ℂ) • rankOneMat (ψ j) := by
        intro j
        have hfac : ∀ i : ι,
            (w i : ℝ) • ((u j : ℂ) • (rankOneMat (ψ j) * rankOneMat (φ i) * rankOneMat (ψ j))) =
            ((u j : ℂ) • rankOneMat (ψ j)) * ((w i : ℂ) • rankOneMat (φ i)) * rankOneMat (ψ j) := by
          intro i
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
          ext a b
          simp [Complex.real_smul]
          ring
        simp_rw [hfac, ← Matrix.sum_mul, ← Matrix.mul_sum, hsumA, Matrix.mul_one,
          Matrix.smul_mul, rankOneMat_mul_self (ψ j) (hψ j)]
      simp_rw [hinner, hsumB]
    rw [hsumA, hs1, hs2]
    ext a b
    simp only [Matrix.smul_apply, Matrix.add_apply, Complex.real_smul, smul_eq_mul,
      Matrix.one_apply]
    have hcoeff : c0 * ((2 * (d : ℝ) + 4 * sd) + (d : ℝ) + (d : ℝ)) = 1 := by
      dsimp [c0]
      have hpos : (d : ℝ) + sd ≠ 0 := by positivity
      field_simp
      ring
    split_ifs <;> simp only [mul_one, mul_zero, add_zero]
    have hcoeffC : (c0 : ℂ) * ((2 * ((d : ℝ) : ℂ) + 4 * (sd : ℂ)) + ((d : ℝ) : ℂ) + ((d : ℝ) : ℂ)) = 1 := by
      exact_mod_cast hcoeff
    simpa [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_add] using hcoeffC
  · intro i
    rw [hG_margA i]
    have h1 : PSD ((1 : Matrix (Fin d) (Fin d) ℂ) - rankOneMat (φ i)) :=
      posSemidef_sub_rankOne (φ i) (hφ i)
    have h2 : PSD ((d : ℝ) • Finset.univ.sum (fun j : κ =>
          (u j : ℂ) • (rankOneMat (ψ j) * rankOneMat (φ i) * rankOneMat (ψ j))) -
        rankOneMat (φ i)) := by
      rw [← hsum_u]
      exact posSemidef_cauchy_schwarz_rankOne u hu ψ hsumB (φ i)
    have hsum_psd : PSD ((c0 * w i : ℝ) •
        (((1 : Matrix (Fin d) (Fin d) ℂ) - rankOneMat (φ i)) +
          ((d : ℝ) • Finset.univ.sum (fun j : κ =>
            (u j : ℂ) • (rankOneMat (ψ j) * rankOneMat (φ i) * rankOneMat (ψ j))) -
            rankOneMat (φ i)))) :=
      psd_smul (mul_nonneg hc0_pos.le (hw i)) (psd_add h1 h2)
    have heq :
        (c0 : ℝ) • ((2 * (d : ℝ) + 4 * sd : ℝ) • ((w i : ℂ) • rankOneMat (φ i)) +
          (w i : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
          (d : ℝ) • ((w i : ℝ) • Finset.univ.sum (fun j : κ =>
            (u j : ℂ) • (rankOneMat (ψ j) * rankOneMat (φ i) * rankOneMat (ψ j))))) -
        ((1 + 1 / sd) / 2 : ℝ) • ((w i : ℂ) • rankOneMat (φ i)) =
        (c0 * w i : ℝ) •
          (((1 : Matrix (Fin d) (Fin d) ℂ) - rankOneMat (φ i)) +
            ((d : ℝ) • Finset.univ.sum (fun j : κ =>
              (u j : ℂ) • (rankOneMat (ψ j) * rankOneMat (φ i) * rankOneMat (ψ j))) -
              rankOneMat (φ i))) := by
      have hcoef_eq : c0 * (2 * (d : ℝ) + 4 * sd + 2) = (1 + 1 / sd) / 2 := by
        dsimp [c0]
        have hsd_ne : sd ≠ 0 := hsd_pos.ne'
        have hden : (d : ℝ) + sd ≠ 0 := by positivity
        field_simp
        nlinarith [hsd_sq]
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
        smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      have hce : (c0 : ℂ) * (2 * ((d : ℝ) : ℂ) + 4 * (sd : ℂ) + 2) = (1 + 1 / (sd : ℂ)) / 2 := by
        exact_mod_cast hcoef_eq
      linear_combination (w i : ℂ) * rankOneMat (φ i) a b * hce
    rw [heq]
    exact hsum_psd
  · intro j
    rw [hG_margB j]
    have h1 : PSD ((1 : Matrix (Fin d) (Fin d) ℂ) - rankOneMat (ψ j)) :=
      posSemidef_sub_rankOne (ψ j) (hψ j)
    have h2 : PSD ((d : ℝ) • Finset.univ.sum (fun i : ι =>
          (w i : ℂ) • (rankOneMat (φ i) * rankOneMat (ψ j) * rankOneMat (φ i))) -
        rankOneMat (ψ j)) := by
      rw [← hsum_w]
      exact posSemidef_cauchy_schwarz_rankOne w hw φ hsumA (ψ j)
    have hsum_psd : PSD ((c0 * u j : ℝ) •
        (((1 : Matrix (Fin d) (Fin d) ℂ) - rankOneMat (ψ j)) +
          ((d : ℝ) • Finset.univ.sum (fun i : ι =>
            (w i : ℂ) • (rankOneMat (φ i) * rankOneMat (ψ j) * rankOneMat (φ i))) -
            rankOneMat (ψ j)))) :=
      psd_smul (mul_nonneg hc0_pos.le (hu j)) (psd_add h1 h2)
    have heq :
        (c0 : ℝ) • ((2 * (d : ℝ) + 4 * sd : ℝ) • ((u j : ℂ) • rankOneMat (ψ j)) +
          (u j : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
          (d : ℝ) • ((u j : ℝ) • Finset.univ.sum (fun i : ι =>
            (w i : ℂ) • (rankOneMat (φ i) * rankOneMat (ψ j) * rankOneMat (φ i))))) -
        ((1 + 1 / sd) / 2 : ℝ) • ((u j : ℂ) • rankOneMat (ψ j)) =
        (c0 * u j : ℝ) •
          (((1 : Matrix (Fin d) (Fin d) ℂ) - rankOneMat (ψ j)) +
            ((d : ℝ) • Finset.univ.sum (fun i : ι =>
              (w i : ℂ) • (rankOneMat (φ i) * rankOneMat (ψ j) * rankOneMat (φ i))) -
              rankOneMat (ψ j))) := by
      have hcoef_eq : c0 * (2 * (d : ℝ) + 4 * sd + 2) = (1 + 1 / sd) / 2 := by
        dsimp [c0]
        have hsd_ne : sd ≠ 0 := hsd_pos.ne'
        have hden : (d : ℝ) + sd ≠ 0 := by positivity
        field_simp
        nlinarith [hsd_sq]
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
        smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      have hce : (c0 : ℂ) * (2 * ((d : ℝ) : ℂ) + 4 * (sd : ℂ) + 2) = (1 + 1 / (sd : ℂ)) / 2 := by
        exact_mod_cast hcoef_eq
      linear_combination (u j : ℂ) * rankOneMat (ψ j) a b * hce
    rw [heq]
    exact hsum_psd

private lemma compatibleAt_upper_bound {d m n : ℕ} (hd : 0 < d)
    (A : Fin m → Matrix (Fin d) (Fin d) ℂ) (B : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (hA : SedlakPOVM.IsPOVM A) (hB : SedlakPOVM.IsPOVM B) :
    SedlakPOVM.CompatibleAt ((1 - 1 / Real.sqrt (d : ℝ)) / 2) A B := by
  letI : PartialOrder ℂ := Complex.partialOrder
  let lam : ℝ := (1 - 1 / Real.sqrt (d : ℝ)) / 2
  have h1lam : 1 - lam = (1 + 1 / Real.sqrt (d : ℝ)) / 2 := by dsimp [lam]; ring
  have hdecA : ∀ a : Fin m, ∃ (w : Fin d → ℝ) (v : Fin d → Fin d → ℂ),
      (∀ k, 0 ≤ w k) ∧
      (∀ k, Finset.univ.sum (fun i : Fin d => star (v k i) * v k i) = 1) ∧
      A a = Finset.univ.sum (fun k : Fin d => (w k : ℂ) • rankOneMat (v k)) :=
    fun a => spectral_rankOne_decomp (hA.1 a)
  have hdecB : ∀ b : Fin n, ∃ (u : Fin d → ℝ) (v : Fin d → Fin d → ℂ),
      (∀ l, 0 ≤ u l) ∧
      (∀ l, Finset.univ.sum (fun i : Fin d => star (v l i) * v l i) = 1) ∧
      B b = Finset.univ.sum (fun l : Fin d => (u l : ℂ) • rankOneMat (v l)) :=
    fun b => spectral_rankOne_decomp (hB.1 b)
  choose wA φA hwA hφA hAeq using hdecA
  choose uB ψB huB hψB hBeq using hdecB
  have hsumA' : Finset.univ.sum (fun p : Fin m × Fin d => (wA p.1 p.2 : ℂ) • rankOneMat (φA p.1 p.2)) = 1 := by
    rw [Fintype.sum_prod_type]
    have h := hA.2
    simp_rw [← hAeq]
    exact h
  have hsumB' : Finset.univ.sum (fun q : Fin n × Fin d => (uB q.1 q.2 : ℂ) • rankOneMat (ψB q.1 q.2)) = 1 := by
    rw [Fintype.sum_prod_type]
    have h := hB.2
    simp_rw [← hBeq]
    exact h
  obtain ⟨Gtilde, hGtilde_psd, hGtilde_sum, hGtilde_mA, hGtilde_mB⟩ :=
    rankOne_joint_povm hd
      (fun p : Fin m × Fin d => wA p.1 p.2) (fun p => hwA p.1 p.2)
      (fun p : Fin m × Fin d => φA p.1 p.2) (fun p => hφA p.1 p.2) hsumA'
      (fun q : Fin n × Fin d => uB q.1 q.2) (fun q => huB q.1 q.2)
      (fun q : Fin n × Fin d => ψB q.1 q.2) (fun q => hψB q.1 q.2) hsumB'
  let G : Fin m × Fin n → Matrix (Fin d) (Fin d) ℂ := fun ab =>
    Finset.univ.sum (fun k : Fin d => Finset.univ.sum (fun l : Fin d => Gtilde ((ab.1, k), (ab.2, l))))
  have hG_psd : ∀ ab, PSD (G ab) := fun ab =>
    psd_sum Finset.univ _ (fun k _ => psd_sum Finset.univ _ (fun l _ => hGtilde_psd _))
  have hG_sum : Finset.univ.sum (fun ab : Fin m × Fin n => G ab) = 1 := by
    rw [← hGtilde_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    dsimp [G]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
  have hG_mA : ∀ a, PSD (Finset.univ.sum (fun b : Fin n => G (a, b)) - (1 - lam) • A a) := by
    intro a
    rw [h1lam, hAeq a, Finset.smul_sum]
    have hsum_eq : Finset.univ.sum (fun b : Fin n => G (a, b)) -
        Finset.univ.sum (fun k : Fin d => ((1 + 1 / Real.sqrt (d : ℝ)) / 2 : ℝ) •
          ((wA a k : ℂ) • rankOneMat (φA a k))) =
        Finset.univ.sum (fun k : Fin d =>
          (Finset.univ.sum (fun q : Fin n × Fin d => Gtilde ((a, k), q)) -
            ((1 + 1 / Real.sqrt (d : ℝ)) / 2 : ℝ) • ((wA a k : ℂ) • rankOneMat (φA a k)))) := by
      rw [Finset.sum_sub_distrib]
      congr 1
      dsimp [G]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Fintype.sum_prod_type]
    rw [hsum_eq]
    exact psd_sum Finset.univ _ (fun k _ => hGtilde_mA (a, k))
  have hG_mB : ∀ b, PSD (Finset.univ.sum (fun a : Fin m => G (a, b)) - (1 - lam) • B b) := by
    intro b
    rw [h1lam, hBeq b, Finset.smul_sum]
    have hsum_eq : Finset.univ.sum (fun a : Fin m => G (a, b)) -
        Finset.univ.sum (fun l : Fin d => ((1 + 1 / Real.sqrt (d : ℝ)) / 2 : ℝ) •
          ((uB b l : ℂ) • rankOneMat (ψB b l))) =
        Finset.univ.sum (fun l : Fin d =>
          (Finset.univ.sum (fun p : Fin m × Fin d => Gtilde (p, (b, l))) -
            ((1 + 1 / Real.sqrt (d : ℝ)) / 2 : ℝ) • ((uB b l : ℂ) • rankOneMat (ψB b l)))) := by
      rw [Finset.sum_sub_distrib]
      congr 1
      dsimp [G]
      have hcomm : Finset.univ.sum (fun a : Fin m =>
            Finset.univ.sum (fun k : Fin d => Finset.univ.sum (fun l : Fin d => Gtilde ((a, k), (b, l))))) =
          Finset.univ.sum (fun l : Fin d =>
            Finset.univ.sum (fun a : Fin m => Finset.univ.sum (fun k : Fin d => Gtilde ((a, k), (b, l))))) := by
        calc Finset.univ.sum (fun a : Fin m =>
              Finset.univ.sum (fun k : Fin d => Finset.univ.sum (fun l : Fin d => Gtilde ((a, k), (b, l)))))
            = Finset.univ.sum (fun a : Fin m =>
              Finset.univ.sum (fun l : Fin d => Finset.univ.sum (fun k : Fin d => Gtilde ((a, k), (b, l))))) :=
              Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
          _ = Finset.univ.sum (fun l : Fin d =>
              Finset.univ.sum (fun a : Fin m => Finset.univ.sum (fun k : Fin d => Gtilde ((a, k), (b, l))))) :=
              Finset.sum_comm
      rw [hcomm]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Fintype.sum_prod_type]
    rw [hsum_eq]
    exact psd_sum Finset.univ _ (fun l _ => hGtilde_mB (b, l))
  by_cases hlam0 : lam = 0
  · refine ⟨A, B, G, hA, hB, ⟨hG_psd, hG_sum⟩, ?_, ?_⟩
    · intro a
      have hd1 : d = 1 := by
        have : Real.sqrt (d : ℝ) = 1 := by
          dsimp [lam] at hlam0
          have hpos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
          field_simp at hlam0
          linarith
        have hsq : (d : ℝ) = 1 := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg d)]
        exact_mod_cast hsq
      have hsub_zero : ∀ a', Finset.univ.sum (fun b : Fin n => G (a', b)) - A a' = 0 := by
        have hsum_zero : Finset.univ.sum (fun a' : Fin m =>
            (Finset.univ.sum (fun b : Fin n => G (a', b)) - A a')) = 0 := by
          rw [Finset.sum_sub_distrib, ← Fintype.sum_prod_type, hG_sum, hA.2, sub_self]
        intro a'
        have htr_sum : Finset.univ.sum (fun a'' : Fin m =>
            Matrix.trace (Finset.univ.sum (fun b : Fin n => G (a'', b)) - A a'')) = 0 := by
          rw [← Matrix.trace_sum, hsum_zero, Matrix.trace_zero]
        have hpsd_a : ∀ a'', PSD (Finset.univ.sum (fun b : Fin n => G (a'', b)) - A a'') := by
          intro a''
          simpa [hlam0] using hG_mA a''
        have htr_nonneg : ∀ a'', 0 ≤ (Matrix.trace (Finset.univ.sum (fun b : Fin n => G (a'', b)) - A a'')).re :=
          fun a'' => psd_trace_re_nonneg (hpsd_a a'')
        have htr_zero : (Matrix.trace (Finset.univ.sum (fun b : Fin n => G (a', b)) - A a')).re = 0 := by
          have hre := congrArg Complex.re htr_sum
          simp only [Complex.re_sum, Complex.zero_re] at hre
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => htr_nonneg i)).mp hre a' (Finset.mem_univ a')
        ext i j
        have hi : i = j := by omega
        subst hi
        have h00 : Matrix.trace (Finset.univ.sum (fun b : Fin n => G (a', b)) - A a') =
            (Finset.univ.sum (fun b : Fin n => G (a', b)) - A a') i i := by
          simp only [Matrix.trace, Matrix.diag_apply]
          rw [Finset.sum_eq_single i]
          · intro k _ hk; exfalso; omega
          · intro hi'; exact (hi' (Finset.mem_univ i)).elim
        have him : ((Finset.univ.sum (fun b : Fin n => G (a', b)) - A a') i i).im = 0 := by
          have hH := (hpsd_a a').1
          have hstar := congrFun (congrFun hH.eq i) i
          simp only [Matrix.conjTranspose_apply, Complex.star_def] at hstar
          have := congrArg Complex.im hstar
          rw [Complex.conj_im] at this
          linarith
        apply Complex.ext
        · rw [h00] at htr_zero; exact htr_zero
        · exact him
      rw [show (1 - 1 / Real.sqrt (d : ℝ)) / 2 = 0 from hlam0, sub_zero, one_smul, zero_smul, add_zero]
      exact sub_eq_zero.mp (hsub_zero a)
    · intro b
      have hsub_zero : ∀ b', Finset.univ.sum (fun a : Fin m => G (a, b')) - B b' = 0 := by
        have hsum_zero : Finset.univ.sum (fun b' : Fin n =>
            (Finset.univ.sum (fun a : Fin m => G (a, b')) - B b')) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_comm, ← Fintype.sum_prod_type, hG_sum, hB.2, sub_self]
        intro b'
        have hd1 : d = 1 := by
          have : Real.sqrt (d : ℝ) = 1 := by
            dsimp [lam] at hlam0
            have hpos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
            field_simp at hlam0
            linarith
          have hsq : (d : ℝ) = 1 := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg d)]
          exact_mod_cast hsq
        have htr_sum : Finset.univ.sum (fun b'' : Fin n =>
            Matrix.trace (Finset.univ.sum (fun a : Fin m => G (a, b'')) - B b'')) = 0 := by
          rw [← Matrix.trace_sum, hsum_zero, Matrix.trace_zero]
        have hpsd_b : ∀ b'', PSD (Finset.univ.sum (fun a : Fin m => G (a, b'')) - B b'') := by
          intro b''
          simpa [hlam0] using hG_mB b''
        have htr_nonneg : ∀ b'', 0 ≤ (Matrix.trace (Finset.univ.sum (fun a : Fin m => G (a, b'')) - B b'')).re :=
          fun b'' => psd_trace_re_nonneg (hpsd_b b'')
        have htr_zero : (Matrix.trace (Finset.univ.sum (fun a : Fin m => G (a, b')) - B b')).re = 0 := by
          have hre := congrArg Complex.re htr_sum
          simp only [Complex.re_sum, Complex.zero_re] at hre
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => htr_nonneg i)).mp hre b' (Finset.mem_univ b')
        ext i j
        have hi : i = j := by omega
        subst hi
        have h00 : Matrix.trace (Finset.univ.sum (fun a : Fin m => G (a, b')) - B b') =
            (Finset.univ.sum (fun a : Fin m => G (a, b')) - B b') i i := by
          simp only [Matrix.trace, Matrix.diag_apply]
          rw [Finset.sum_eq_single i]
          · intro k _ hk; exfalso; omega
          · intro hi'; exact (hi' (Finset.mem_univ i)).elim
        have him : ((Finset.univ.sum (fun a : Fin m => G (a, b')) - B b') i i).im = 0 := by
          have hH := (hpsd_b b').1
          have hstar := congrFun (congrFun hH.eq i) i
          simp only [Matrix.conjTranspose_apply, Complex.star_def] at hstar
          have := congrArg Complex.im hstar
          rw [Complex.conj_im] at this
          linarith
        apply Complex.ext
        · rw [h00] at htr_zero; exact htr_zero
        · exact him
      rw [show (1 - 1 / Real.sqrt (d : ℝ)) / 2 = 0 from hlam0, sub_zero, one_smul, zero_smul, add_zero]
      exact sub_eq_zero.mp (hsub_zero b)
  · have hlam_pos : 0 < lam := by
      have hge1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
        rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg d)]
        exact_mod_cast hd
      have hle1 : 1 / Real.sqrt (d : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact hge1
      have hge0 : 0 ≤ lam := by dsimp [lam]; linarith
      exact lt_of_le_of_ne hge0 (Ne.symm hlam0)
    let E : Fin m → Matrix (Fin d) (Fin d) ℂ := fun a =>
      (1 / lam : ℝ) • (Finset.univ.sum (fun b : Fin n => G (a, b)) - (1 - lam) • A a)
    let F : Fin n → Matrix (Fin d) (Fin d) ℂ := fun b =>
      (1 / lam : ℝ) • (Finset.univ.sum (fun a : Fin m => G (a, b)) - (1 - lam) • B b)
    refine ⟨E, F, G, ?_, ?_, ⟨hG_psd, hG_sum⟩, ?_, ?_⟩
    · refine ⟨fun a => psd_smul (by positivity) (hG_mA a), ?_⟩
      dsimp [E]
      rw [← Finset.smul_sum, Finset.sum_sub_distrib, ← Fintype.sum_prod_type, hG_sum,
        ← Finset.smul_sum, hA.2]
      ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Complex.real_smul, smul_eq_mul]
      split_ifs
      · have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
        push_cast
        field_simp
        ring
      · ring
    · refine ⟨fun b => psd_smul (by positivity) (hG_mB b), ?_⟩
      dsimp [F]
      rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_comm, ← Fintype.sum_prod_type,
        hG_sum, ← Finset.smul_sum, hB.2]
      ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Complex.real_smul, smul_eq_mul]
      split_ifs
      · have hlam_ne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
        push_cast
        field_simp
        ring
      · ring
    · intro a
      dsimp [E]
      change Finset.univ.sum (fun b : Fin n => G (a, b)) =
        (1 - lam) • A a + lam • ((1 / lam : ℝ) • (Finset.univ.sum (fun b : Fin n => G (a, b)) - (1 - lam) • A a))
      rw [smul_smul, mul_one_div_cancel hlam_pos.ne', one_smul, add_sub_cancel]
    · intro b
      dsimp [F]
      change Finset.univ.sum (fun a : Fin m => G (a, b)) =
        (1 - lam) • B b + lam • ((1 / lam : ℝ) • (Finset.univ.sum (fun a : Fin m => G (a, b)) - (1 - lam) • B b))
      rw [smul_smul, mul_one_div_cancel hlam_pos.ne', one_smul, add_sub_cancel]

private lemma trace_mul_posSemidef_re_nonneg {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : PSD A) (hB : PSD B) :
    0 ≤ (Matrix.trace (A * B)).re := by
  letI : PartialOrder ℂ := Complex.partialOrder
  obtain ⟨w, v, hw, _, hAeq⟩ := spectral_rankOne_decomp hA
  rw [hAeq, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_nonneg (fun k _ => ?_)
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  refine mul_nonneg (hw k) ?_
  have htr : Matrix.trace (rankOneMat (v k) * B) = star (v k) ⬝ᵥ B.mulVec (v k) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rankOneMat, dotProduct,
      Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  rw [htr]
  have hge := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 (v k)
  rw [Complex.le_def] at hge
  exact hge.1

private lemma posSemidef_sum_two_rankOne_le {d : ℕ} (u v : Fin d → ℂ) (c : ℝ) (hc : 0 ≤ c)
    (hu : Finset.univ.sum (fun i : Fin d => star (u i) * u i) = 1)
    (hv : Finset.univ.sum (fun i : Fin d => star (v i) * v i) = 1)
    (huv : ‖Finset.univ.sum (fun i : Fin d => star (u i) * v i)‖ ≤ c) :
    PSD (((1 + c : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ)) - (rankOneMat u + rankOneMat v)) := by
  have hH : (((1 + c : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ)) - (rankOneMat u + rankOneMat v)).IsHermitian := by
    apply Matrix.IsHermitian.sub
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
    · exact (rankOneMat_isHermitian u).add (rankOneMat_isHermitian v)
  apply posSemidef_of_re_nonneg hH
  intro x
  let α : ℂ := Finset.univ.sum (fun i : Fin d => star (u i) * x i)
  let β : ℂ := Finset.univ.sum (fun i : Fin d => star (v i) * x i)
  let γ : ℂ := Finset.univ.sum (fun i : Fin d => star (u i) * v i)
  let z : Fin d → ℂ := fun i => ((1 + c : ℝ) : ℂ) * x i - α * u i - β * v i
  have hz_nonneg : 0 ≤ Finset.univ.sum (fun i : Fin d => ‖z i‖ ^ 2) :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hz_re : Finset.univ.sum (fun i : Fin d => ‖z i‖ ^ 2) = (star z ⬝ᵥ z).re := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => (re_star_mul_self (z i)).symm)
  have hu_norm : (star u ⬝ᵥ u) = 1 := hu
  have hv_norm : (star v ⬝ᵥ v) = 1 := hv
  have hux : star u ⬝ᵥ x = α := rfl
  have hvx : star v ⬝ᵥ x = β := rfl
  have hxu : star x ⬝ᵥ u = star α := by
    simp only [α, dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hxv : star x ⬝ᵥ v = star β := by
    simp only [β, dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have huv_eq : star u ⬝ᵥ v = γ := rfl
  have hvu_eq : star v ⬝ᵥ u = star γ := by
    simp only [γ, dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hz_expand : star z ⬝ᵥ z =
      (((1 + c) ^ 2 : ℝ) : ℂ) * (star x ⬝ᵥ x) -
      ((1 + 2 * c : ℝ) : ℂ) * (α * star α + β * star β) +
      (star α * β * γ + α * star β * star γ) := by
    have hsplit : star z ⬝ᵥ z =
        Finset.univ.sum (fun i : Fin d =>
          (((1 + c : ℝ) : ℂ) * star (x i) - star α * star (u i) - star β * star (v i)) *
          (((1 + c : ℝ) : ℂ) * x i - α * u i - β * v i)) := by
      simp only [dotProduct, Pi.star_apply, z, star_sub, star_mul', Complex.star_def,
        Complex.conj_ofReal]
    rw [hsplit]
    have hexp : ∀ i : Fin d,
        (((1 + c : ℝ) : ℂ) * star (x i) - star α * star (u i) - star β * star (v i)) *
          (((1 + c : ℝ) : ℂ) * x i - α * u i - β * v i) =
        (((1 + c) ^ 2 : ℝ) : ℂ) * (star (x i) * x i) -
        ((1 + c : ℝ) : ℂ) * α * (star (x i) * u i) -
        ((1 + c : ℝ) : ℂ) * β * (star (x i) * v i) -
        ((1 + c : ℝ) : ℂ) * star α * (star (u i) * x i) +
        (star α * α) * (star (u i) * u i) +
        (star α * β) * (star (u i) * v i) -
        ((1 + c : ℝ) : ℂ) * star β * (star (v i) * x i) +
        (star β * α) * (star (v i) * u i) +
        (star β * β) * (star (v i) * v i) := by
      intro i; push_cast; ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (((1 + c) ^ 2 : ℝ) : ℂ) * (star x ⬝ᵥ x) -
        ((1 + c : ℝ) : ℂ) * α * (star x ⬝ᵥ u) -
        ((1 + c : ℝ) : ℂ) * β * (star x ⬝ᵥ v) -
        ((1 + c : ℝ) : ℂ) * star α * (star u ⬝ᵥ x) +
        (star α * α) * (star u ⬝ᵥ u) +
        (star α * β) * (star u ⬝ᵥ v) -
        ((1 + c : ℝ) : ℂ) * star β * (star v ⬝ᵥ x) +
        (star β * α) * (star v ⬝ᵥ u) +
        (star β * β) * (star v ⬝ᵥ v) = _
    rw [hu_norm, hv_norm, hux, hvx, hxu, hxv, huv_eq, hvu_eq]
    push_cast
    ring
  have hcross : (star α * β * γ + α * star β * star γ).re ≤ c * (‖α‖ ^ 2 + ‖β‖ ^ 2) := by
    have hconj : α * star β * star γ = star (star α * β * γ) := by
      simp only [star_mul', star_star, mul_comm, mul_left_comm, mul_assoc]
    rw [hconj, Complex.add_re]
    have hre_star : (star (star α * β * γ)).re = (star α * β * γ).re := by
      rw [Complex.star_def, Complex.conj_re]
    rw [hre_star]
    have hle1 : (star α * β * γ).re ≤ ‖star α * β * γ‖ := Complex.re_le_norm _
    have hle2 : ‖star α * β * γ‖ ≤ ‖α‖ * ‖β‖ * c := by
      rw [norm_mul, norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left huv (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have h2ab : 2 * (‖α‖ * ‖β‖) ≤ ‖α‖ ^ 2 + ‖β‖ ^ 2 := by nlinarith [sq_nonneg (‖α‖ - ‖β‖)]
    nlinarith
  have hα2 : (α * star α).re = ‖α‖ ^ 2 := re_mul_star_self α
  have hβ2 : (β * star β).re = ‖β‖ ^ 2 := re_mul_star_self β
  have hquad_u : (star x ⬝ᵥ (rankOneMat u).mulVec x).re = ‖α‖ ^ 2 := by
    rw [quadForm_rankOneMat]
    have h1 : (Finset.univ.sum (fun i : Fin d => star (x i) * u i)) = star α := hxu
    rw [h1, star_star, mul_comm, hα2]
  have hquad_v : (star x ⬝ᵥ (rankOneMat v).mulVec x).re = ‖β‖ ^ 2 := by
    rw [quadForm_rankOneMat]
    have h1 : (Finset.univ.sum (fun i : Fin d => star (x i) * v i)) = star β := hxv
    rw [h1, star_star, mul_comm, hβ2]
  have hre_z : 0 ≤ (1 + c) ^ 2 * (star x ⬝ᵥ x).re - (1 + c) * (‖α‖ ^ 2 + ‖β‖ ^ 2) := by
    have h0 : 0 ≤ (star z ⬝ᵥ z).re := by linarith
    rw [hz_expand, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.add_re, hα2, hβ2] at h0
    linarith
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, Complex.sub_re, Complex.add_re,
    Complex.real_smul, Complex.re_ofReal_mul, hquad_u, hquad_v]
  nlinarith

private noncomputable def dftMatrix (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) *
    Complex.exp ((2 * Real.pi * (i.val : ℝ) * (j.val : ℝ) / (d : ℝ) : ℝ) * Complex.I)

private lemma dftMatrix_unitary {d : ℕ} (hd : 0 < d) :
    (dftMatrix d).conjTranspose * dftMatrix d = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dftMatrix, Matrix.one_apply,
    star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
  have hterm : ∀ k : Fin d,
      ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) *
        Complex.exp (starRingEnd ℂ (((2 * Real.pi * (k.val : ℝ) * (a.val : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I)) *
      (((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (k.val : ℝ) * (b.val : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I)) =
      ((1 / (d : ℝ) : ℝ) : ℂ) *
        (Complex.exp (((2 * Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / (d : ℝ) : ℝ) : ℂ) * Complex.I)) ^ k.val := by
    intro k
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_nat_mul]
    have hmul : ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) =
        ((1 / (d : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [one_div_mul_one_div, Real.mul_self_sqrt (Nat.cast_nonneg d)]
    calc ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) *
          Complex.exp (↑(2 * Real.pi * ↑k.val * ↑a.val / ↑d) * -Complex.I) *
        (((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) *
          Complex.exp (↑(2 * Real.pi * ↑k.val * ↑b.val / ↑d) * Complex.I))
        = (((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (d : ℝ) : ℝ) : ℂ)) *
          (Complex.exp (↑(2 * Real.pi * ↑k.val * ↑a.val / ↑d) * -Complex.I) *
           Complex.exp (↑(2 * Real.pi * ↑k.val * ↑b.val / ↑d) * Complex.I)) := by ring
      _ = ((1 / (d : ℝ) : ℝ) : ℂ) *
          Complex.exp (↑k.val * (↑(2 * Real.pi * (↑b.val - ↑a.val) / ↑d) * Complex.I)) := by
          rw [hmul, ← Complex.exp_add]
          congr 2
          push_cast
          ring
  simp_rw [hterm, ← Finset.mul_sum]
  set ζ : ℂ := Complex.exp (((2 * Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / (d : ℝ) : ℝ) : ℂ) * Complex.I)
  by_cases hab : a = b
  · subst hab
    have hζ : ζ = 1 := by simp [ζ]
    rw [if_pos rfl, hζ]
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    push_cast
    field_simp
  · rw [if_neg hab]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hmul : (((2 * Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / (d : ℝ) : ℝ) : ℂ) * Complex.I) =
          (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
        rw [hn]; push_cast; ring
      have hre : (2 * Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / (d : ℝ)) = 2 * Real.pi * (n : ℝ) := by
        have := congrArg Complex.im hmul
        simpa using this
      have hpi0 : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      have hdiv : ((b.val : ℝ) - (a.val : ℝ)) / (d : ℝ) = (n : ℝ) := by
        have h1' : 2 * Real.pi * (((b.val : ℝ) - (a.val : ℝ)) / (d : ℝ)) = 2 * Real.pi * (n : ℝ) := by
          rw [← hre]; ring
        exact mul_left_cancel₀ hpi0 h1'
      have hlt1 : |((b.val : ℝ) - (a.val : ℝ)) / (d : ℝ)| < 1 := by
        rw [abs_div, abs_of_pos hd_pos, div_lt_one hd_pos, abs_lt]
        have ha : (a.val : ℝ) < (d : ℝ) := Nat.cast_lt.mpr a.isLt
        have hb : (b.val : ℝ) < (d : ℝ) := Nat.cast_lt.mpr b.isLt
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a.val, Nat.cast_nonneg (α := ℝ) b.val]
      rw [hdiv] at hlt1
      have hn0 : n = 0 := by
        have hlt_int : |n| < 1 := by exact_mod_cast hlt1
        rw [abs_lt] at hlt_int
        omega
      rw [hn0, Int.cast_zero] at hdiv
      have hba : (b.val : ℝ) = (a.val : ℝ) := by
        have := (div_eq_zero_iff.mp hdiv).resolve_right hd_pos.ne'
        linarith
      exact hab (Fin.ext (by exact_mod_cast hba.symm))
    have hζ_pow : ζ ^ d = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have hexp : (d : ℂ) * (((2 * Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / (d : ℝ) : ℝ) : ℂ) * Complex.I) =
          (((b.val : ℤ) - (a.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        have hd0' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
        field_simp
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom : Finset.univ.sum (fun k : Fin d => ζ ^ k.val) = 0 := by
      have hsum_range : Finset.univ.sum (fun k : Fin d => ζ ^ k.val) =
          (Finset.range d).sum (fun k => ζ ^ k) := Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) d
      rw [hsum_range]
      have hmul_geom := geom_sum_mul ζ d
      rw [hζ_pow, sub_self] at hmul_geom
      exact (mul_eq_zero.mp hmul_geom).resolve_right (sub_ne_zero.mpr hζ_ne)
    rw [hgeom, mul_zero]

private lemma basisEffects_isPOVM {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U.conjTranspose * U = 1) :
    SedlakPOVM.IsPOVM (SedlakPOVM.basisEffects U) := by
  refine ⟨fun a => rankOneMat_posSemidef (fun i => U i a), ?_⟩
  have hUU : U * U.conjTranspose = 1 := mul_eq_one_comm.mp hU
  ext i j
  have hij := congrFun (congrFun hUU i) j
  simpa [Matrix.sum_apply, SedlakPOVM.basisEffects, Matrix.mul_apply, Matrix.conjTranspose_apply] using hij

private lemma dft_robustness_lower_bound {d : ℕ} (hd : 0 < d) (lam : ℝ) (hlam0 : 0 ≤ lam)
    (hcomp : SedlakPOVM.CompatibleAt lam
      (SedlakPOVM.basisEffects (1 : Matrix (Fin d) (Fin d) ℂ))
      (SedlakPOVM.basisEffects (dftMatrix d))) :
    (1 - 1 / Real.sqrt (d : ℝ)) / 2 ≤ lam := by
  obtain ⟨E, F, G, hE, hF, hG, hGA, hGB⟩ := hcomp
  let A := SedlakPOVM.basisEffects (1 : Matrix (Fin d) (Fin d) ℂ)
  let B := SedlakPOVM.basisEffects (dftMatrix d)
  let c : ℝ := 1 / Real.sqrt (d : ℝ)
  have hc_nonneg : 0 ≤ c := by positivity
  have hAB_le : ∀ a b : Fin d, PSD (((1 + c : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ)) - (A a + B b)) := by
    intro a b
    have hu : Finset.univ.sum (fun i : Fin d => star ((1 : Matrix (Fin d) (Fin d) ℂ) i a) *
        (1 : Matrix (Fin d) (Fin d) ℂ) i a) = 1 := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro i _ hia; simp [hia]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    have hv : Finset.univ.sum (fun i : Fin d => star (dftMatrix d i b) * dftMatrix d i b) = 1 := by
      have h1 := congrFun (congrFun (dftMatrix_unitary hd) b) b
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h1
    have huv : ‖Finset.univ.sum (fun i : Fin d => star ((1 : Matrix (Fin d) (Fin d) ℂ) i a) * dftMatrix d i b)‖ ≤ c := by
      have hsum : Finset.univ.sum (fun i : Fin d => star ((1 : Matrix (Fin d) (Fin d) ℂ) i a) * dftMatrix d i b) =
          dftMatrix d a b := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro i _ hia; simp [hia]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      rw [hsum]
      dsimp [dftMatrix, c]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    exact posSemidef_sum_two_rankOne_le (fun i => (1 : Matrix (Fin d) (Fin d) ℂ) i a)
      (fun i => dftMatrix d i b) c hc_nonneg hu hv huv
  have htr_le : Finset.univ.sum (fun p : Fin d × Fin d => (Matrix.trace ((A p.1 + B p.2) * G p)).re) ≤
      (1 + c) * (d : ℝ) := by
    have h1 : Finset.univ.sum (fun p : Fin d × Fin d =>
          (Matrix.trace ((((1 + c : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ)) - (A p.1 + B p.2)) * G p)).re) ≥ 0 :=
      Finset.sum_nonneg (fun p _ => trace_mul_posSemidef_re_nonneg (hAB_le p.1 p.2) (hG.1 p))
    have h2 : Finset.univ.sum (fun p : Fin d × Fin d =>
          (Matrix.trace ((((1 + c : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ)) - (A p.1 + B p.2)) * G p)).re) =
        (1 + c) * (d : ℝ) -
        Finset.univ.sum (fun p : Fin d × Fin d => (Matrix.trace ((A p.1 + B p.2) * G p)).re) := by
      simp_rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, Finset.sum_sub_distrib]
      congr 1
      simp_rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Complex.real_smul,
        Complex.re_ofReal_mul, ← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, hG.2,
        Matrix.trace_one, Fintype.card_fin, Complex.natCast_re]
    linarith
  have htr_ge : (1 - lam) * (2 * (d : ℝ)) ≤
      Finset.univ.sum (fun p : Fin d × Fin d => (Matrix.trace ((A p.1 + B p.2) * G p)).re) := by
    have hsplit : Finset.univ.sum (fun p : Fin d × Fin d => (Matrix.trace ((A p.1 + B p.2) * G p)).re) =
        Finset.univ.sum (fun a : Fin d => (Matrix.trace (A a * Finset.univ.sum (fun b : Fin d => G (a, b)))).re) +
        Finset.univ.sum (fun b : Fin d => (Matrix.trace (B b * Finset.univ.sum (fun a : Fin d => G (a, b)))).re) := by
      simp_rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re, Finset.sum_add_distrib]
      congr 1
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      · rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    rw [hsplit]
    have hsumA_ge : (1 - lam) * (d : ℝ) ≤
        Finset.univ.sum (fun a : Fin d => (Matrix.trace (A a * Finset.univ.sum (fun b : Fin d => G (a, b)))).re) := by
      have hterm : ∀ a : Fin d, (1 - lam) ≤ (Matrix.trace (A a * Finset.univ.sum (fun b : Fin d => G (a, b)))).re := by
        intro a
        rw [hGA a, Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul,
          Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, Complex.real_smul,
          Complex.real_smul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
        have hAA : Matrix.trace (A a * A a) = 1 := by
          have hu : Finset.univ.sum (fun i : Fin d => star ((1 : Matrix (Fin d) (Fin d) ℂ) i a) *
              (1 : Matrix (Fin d) (Fin d) ℂ) i a) = 1 := by
            rw [Finset.sum_eq_single a]
            · simp
            · intro i _ hia; simp [hia]
            · intro ha; exact (ha (Finset.mem_univ a)).elim
          change Matrix.trace (rankOneMat _ * rankOneMat _) = 1
          rw [rankOneMat_mul_self _ hu, rankOneMat_trace _ hu]
        rw [hAA, Complex.one_re, mul_one]
        have hEA : 0 ≤ (Matrix.trace (A a * E a)).re :=
          trace_mul_posSemidef_re_nonneg (rankOneMat_posSemidef _) (hE.1 a)
        nlinarith
      calc (1 - lam) * (d : ℝ) = Finset.univ.sum (fun _ : Fin d => (1 - lam)) := by
            simp; ring
        _ ≤ Finset.univ.sum (fun a : Fin d => (Matrix.trace (A a * Finset.univ.sum (fun b : Fin d => G (a, b)))).re) :=
            Finset.sum_le_sum (fun a _ => hterm a)
    have hsumB_ge : (1 - lam) * (d : ℝ) ≤
        Finset.univ.sum (fun b : Fin d => (Matrix.trace (B b * Finset.univ.sum (fun a : Fin d => G (a, b)))).re) := by
      have hterm : ∀ b : Fin d, (1 - lam) ≤ (Matrix.trace (B b * Finset.univ.sum (fun a : Fin d => G (a, b)))).re := by
        intro b
        rw [hGB b, Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul,
          Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, Complex.real_smul,
          Complex.real_smul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
        have hBB : Matrix.trace (B b * B b) = 1 := by
          have hv : Finset.univ.sum (fun i : Fin d => star (dftMatrix d i b) * dftMatrix d i b) = 1 := by
            have h1 := congrFun (congrFun (dftMatrix_unitary hd) b) b
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h1
          change Matrix.trace (rankOneMat _ * rankOneMat _) = 1
          rw [rankOneMat_mul_self _ hv, rankOneMat_trace _ hv]
        rw [hBB, Complex.one_re, mul_one]
        have hFB : 0 ≤ (Matrix.trace (B b * F b)).re :=
          trace_mul_posSemidef_re_nonneg (rankOneMat_posSemidef _) (hF.1 b)
        nlinarith
      calc (1 - lam) * (d : ℝ) = Finset.univ.sum (fun _ : Fin d => (1 - lam)) := by
            simp; ring
        _ ≤ Finset.univ.sum (fun b : Fin d => (Matrix.trace (B b * Finset.univ.sum (fun a : Fin d => G (a, b)))).re) :=
            Finset.sum_le_sum (fun b _ => hterm b)
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  nlinarith

theorem wishpool_solution : wishpool_target_prop := by
  intro d hd
  have hlam_ge0 : 0 ≤ (1 - 1 / Real.sqrt (d : ℝ)) / 2 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
      rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg d)]
      exact_mod_cast hd
    have h2 : 1 / Real.sqrt (d : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact h1
    linarith
  have hlam_le1 : (1 - 1 / Real.sqrt (d : ℝ)) / 2 ≤ 1 := by
    have hpos : 0 < 1 / Real.sqrt (d : ℝ) := by positivity
    linarith
  have hupper : ∀ (m n : ℕ) (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
      (B : Fin n → Matrix (Fin d) (Fin d) ℂ),
      0 < m → 0 < n → SedlakPOVM.IsPOVM A → SedlakPOVM.IsPOVM B →
      SedlakPOVM.robustness A B ≤ (1 - 1 / Real.sqrt (d : ℝ)) / 2 := by
    intro m n A B _ _ hA hB
    unfold SedlakPOVM.robustness
    refine csInf_le ⟨0, fun x hx => hx.1⟩ ⟨hlam_ge0, hlam_le1, compatibleAt_upper_bound hd A B hA hB⟩
  refine ⟨hupper, 1, dftMatrix d, by simp, dftMatrix_unitary hd, ?_,
    basisEffects_isPOVM (by simp), basisEffects_isPOVM (dftMatrix_unitary hd), ?_⟩
  · intro a b
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, dftMatrix, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt (d : ℝ)),
      Complex.norm_exp_ofReal_mul_I, mul_one, one_div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  · apply le_antisymm
    · exact hupper d d _ _ hd hd (basisEffects_isPOVM (by simp)) (basisEffects_isPOVM (dftMatrix_unitary hd))
    · unfold SedlakPOVM.robustness
      refine le_csInf ⟨(1 - 1 / Real.sqrt (d : ℝ)) / 2, hlam_ge0, hlam_le1,
        compatibleAt_upper_bound hd _ _ (basisEffects_isPOVM (by simp)) (basisEffects_isPOVM (dftMatrix_unitary hd))⟩ ?_
      intro lam hlam
      exact dft_robustness_lower_bound hd lam hlam.1 hlam.2.2
