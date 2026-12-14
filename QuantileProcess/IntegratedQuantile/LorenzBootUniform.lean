/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import QuantileProcess.IntegratedQuantile.LorenzUniform
import QuantileProcess.IntegratedQuantile.BootstrapUniform
import QuantileProcess.Core.Delta.ConditionalDelta

/-!
# The bootstrap for the Lorenz process in the uniform norm

The bootstrap Lorenz process in `C([0, 1])` is `𝕃_n^* = √n (L̂_n^* - L̂_n)` (`bootLorenzC x n I`),
with `L̂_n^*` the Lorenz curve of Efron's resample `I` (convention `L̂_n^*(u) = u` when
`X̄_n^* = 0`). It is a deterministic function of the data and the resample.

* `lorenz_bootstrap_uniform`: under `E X² < ∞`, `E X ≠ 0` and continuity of `Q` on `(0, 1)`,
  `d_BL(𝓛^*(𝕃_n^*), 𝓛(𝕃)) → 0` almost surely, `𝓛(𝕃)` the limit law of `𝕃_n` in `C([0, 1])`.
  Through `bootstrap_uniform`. Nonnegativity of the observations is not used.

Proof. With `W_n^* = √n (GL_n^* - GL_n)` (`bootIqProcC`), `W_n^*(1) = √n (X̄_n^* - X̄_n)` and,
when `X̄_n, X̄_n^* ≠ 0`, the exact bootstrap identity `𝕃_n^* = (X̄_n^*)⁻¹ (W_n^* - W_n^*(1) L̂_n)`
(`bootLorenzC_eq`), with `X̄_n^* = X̄_n + W_n^*(1)/√n`. Almost surely `X̄_n → E X` (strong law),
`GL_n → GL` uniformly (the envelope bound `‖GL_G - GL_F‖_∞ ≤ ‖G̃ - F̃‖_A` of the inverse map and
the Glivenko–Cantelli theorem in `A`), hence `L̂_n → L` uniformly, and
`d_BL(𝓛^*(W_n^*), 𝓛(W)) → 0` (`bootstrap_uniform`). Along any subsequence on which `W_n^*`
converges to `w`, `𝕃_n^* → (w - w(1) L)/E X`; the extended continuous mapping argument for finite
mixtures (`tendsto_avg_min_two_of_dBL`) gives `d_BL(𝓛^*(𝕃_n^*), 𝓛(W) ∘ Φ⁻¹) → 0` with
`Φ(w) = (w - w(1) L)/E X` (`lorenzMapC`), which is the limit law of `𝕃_n`
(`lorenz_uniform_of_tendsto`).
-/

namespace QuantileProcess.IntegratedQuantile

open Set Filter Topology MeasureTheory ProbabilityTheory QuantileProcess.Core
open scoped ENNReal NNReal

/-! ### Deterministic facts -/

/-- `𝕃_n^* = √n (L̂_n^* - L̂_n)` in `C([0, 1])` for the resample `I`. -/
noncomputable def bootLorenzC (x : ℕ → ℝ) (n : ℕ) (I : Fin n → Fin n) : C(unitInterval, ℝ) :=
  √(n : ℝ) • (empLorenzC (resample x n I) n - empLorenzC x n)

/-- `GL_n(1) = X̄_n` for `n ≥ 1`. -/
theorem empIntQuantileC_one {n : ℕ} (hn : 0 < n) (y : ℕ → ℝ) :
    empIntQuantileC y n 1 = sampleMean y n := by
  rw [empIntQuantileC_apply, Set.Icc.coe_one, intQuantileFn_empCdf_one hn]
  rfl

/-- `W_n^*(1) = √n (X̄_n^* - X̄_n)`. -/
theorem bootIqProcC_one {n : ℕ} (hn : 0 < n) (x : ℕ → ℝ) (I : Fin n → Fin n) :
    bootIqProcC x n I 1 = √(n : ℝ) * (sampleMean (resample x n I) n - sampleMean x n) := by
  simp only [bootIqProcC, ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul,
    empIntQuantileC_one hn]

/-- **The bootstrap identity**: for `X̄_n ≠ 0` and `X̄_n^* ≠ 0`,
`𝕃_n^* = (X̄_n^*)⁻¹ (W_n^* - W_n^*(1) L̂_n)`. -/
theorem bootLorenzC_eq {n : ℕ} (hn : 0 < n) {x : ℕ → ℝ} {I : Fin n → Fin n}
    (h : sampleMean x n ≠ 0) (h' : sampleMean (resample x n I) n ≠ 0) :
    bootLorenzC x n I = (sampleMean (resample x n I) n)⁻¹ •
      (bootIqProcC x n I - bootIqProcC x n I 1 • empLorenzC x n) := by
  rw [bootIqProcC_one hn]
  ext u
  simp only [bootLorenzC, bootIqProcC, empLorenzC, h, h', ↓reduceIte,
    ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul]
  field_simp
  ring

/-- The envelope bound of the inverse map: `|GL_G(u) - GL_F(u)| ≤ ‖G̃ - F̃‖_A` on `(0, 1)`, with
`‖G̃ - F̃‖_A = ‖prim G - prim F‖`. -/
theorem abs_intQuantileFn_sub_le_norm_prim_sub {F G : ℝ → ℝ} (hF : IsIntegrableCDF F)
    (hG : IsIntegrableCDF G) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    |intQuantileFn G u - intQuantileFn F u| ≤ ‖prim G - prim F‖ := by
  have hp : ∀ x : ℝ, intCdf G x = intCdf F x + 1 * (prim G - prim F) x := fun x => by
    rw [intCdf_eq_prim hG, intCdf_eq_prim hF, ContinuousMap.sub_apply]
    ring
  obtain ⟨h1, h2⟩ := envelope hF hG one_pos _ hp hu
  rw [div_one] at h1 h2
  have b1 := (prim G - prim F).norm_coe_le_norm (quantileFn F u : EReal)
  have b2 := (prim G - prim F).norm_coe_le_norm (quantileFn G u : EReal)
  rw [Real.norm_eq_abs] at b1 b2
  rw [abs_le]
  constructor
  · linarith [le_abs_self ((prim G - prim F) (quantileFn F u : EReal))]
  · linarith [neg_abs_le ((prim G - prim F) (quantileFn G u : EReal))]

/-- `‖GL_G - GL_F‖_∞ ≤ ‖G̃ - F̃‖_A` on `[0, 1]`, for any continuous representatives `f`, `g` of
`GL_G`, `GL_F` on `[0, 1]`. -/
theorem norm_sub_le_norm_prim_sub {F G : ℝ → ℝ} (hF : IsIntegrableCDF F) (hG : IsIntegrableCDF G)
    (f g : C(unitInterval, ℝ)) (hf : ∀ u : unitInterval, f u = intQuantileFn G u)
    (hg : ∀ u : unitInterval, g u = intQuantileFn F u) :
    ‖f - g‖ ≤ ‖prim G - prim F‖ := by
  have hc : 0 ≤ ‖prim G - prim F‖ := norm_nonneg _
  have hin : ∀ u : unitInterval, (u : ℝ) ∈ Ioo 0 1 → |(f - g) u| ≤ ‖prim G - prim F‖ :=
    fun u hu => by
      rw [ContinuousMap.sub_apply, hf, hg]
      exact abs_intQuantileFn_sub_le_norm_prim_sub hF hG hu
  refine (ContinuousMap.norm_le _ hc).mpr fun u => ?_
  rw [Real.norm_eq_abs]
  rcases eq_or_lt_of_le u.2.1 with h0 | h0
  · have hu0 : u = 0 := Subtype.ext h0.symm
    rw [hu0, ContinuousMap.sub_apply, hf, hg, Set.Icc.coe_zero]
    simp [intQuantileFn, hc]
  rcases eq_or_lt_of_le u.2.2 with h1 | h1
  · -- `u = 1`: a limit of interior points
    have hu1 : u = 1 := Subtype.ext h1
    have hmem : ∀ k : ℕ, (1 - 1 / ((k : ℝ) + 2)) ∈ Ioo (0 : ℝ) 1 := fun k => by
      have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have h3 : 1 / ((k : ℝ) + 2) < 1 := by
        rw [div_lt_one h2]
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have h4 : 0 < 1 / ((k : ℝ) + 2) := by positivity
      constructor <;> linarith
    let v : ℕ → unitInterval := fun k => ⟨1 - 1 / ((k : ℝ) + 2), Ioo_subset_Icc_self (hmem k)⟩
    have hvlim : Tendsto v atTop (𝓝 1) := by
      rw [tendsto_subtype_rng, Set.Icc.coe_one]
      have h5 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h6 := (tendsto_const_nhds (x := (1 : ℝ))).sub h5
      rw [sub_zero] at h6
      exact h6
    have hlim : Tendsto (fun k => |(f - g) (v k)|) atTop (𝓝 |(f - g) 1|) :=
      (((f - g).continuous.tendsto 1).comp hvlim).abs
    rw [hu1]
    exact le_of_tendsto' hlim fun k => hin (v k) (hmem k)
  · exact hin u ⟨h0, h1⟩

/-! ### The pathwise argument -/

/-- **The bootstrap of the Lorenz process, pathwise.** For a fixed data sequence `x` with
`X̄_n → m ≠ 0`, `L̂_n → L` in `C([0, 1])` and `d_BL(𝓛^*(W_n^*), ν) → 0`, the conditional laws of
`𝕃_n^*` converge in `d_BL` to `ν ∘ Φ⁻¹`, `Φ(w) = (w - w(1) L)/m`. -/
theorem tendsto_dBL_bootLorenzC_of_pathwise {x : ℕ → ℝ} {m : ℝ} (hm : m ≠ 0)
    {L : C(unitInterval, ℝ)} (M : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ))
    (hM : ∀ w, M w = m⁻¹ • (w - w 1 • L))
    (hmean : Tendsto (fun n => sampleMean x n) atTop (𝓝 m))
    (hL : Tendsto (fun n => empLorenzC x n) atTop (𝓝 L))
    (ν : Measure C(unitInterval, ℝ)) [IsProbabilityMeasure ν]
    (hd : Tendsto (fun n => dBL (bootLaw n (bootIqProcC x n)) ν) atTop (𝓝 0)) :
    Tendsto (fun n => dBL (bootLaw n (bootLorenzC x n)) (ν.map M)) atTop (𝓝 0) := by
  set hh : ∀ n : ℕ, (Fin n → Fin n) → C(unitInterval, ℝ) := fun n I => bootIqProcC x n I
    with hhh
  set yy : ∀ n : ℕ, (Fin n → Fin n) → C(unitInterval, ℝ) := fun n I => bootLorenzC x n I
    with hyy
  have : ∀ n, Nonempty (Fin n → Fin n) := fun n => ⟨id⟩
  have havg := tendsto_avg_min_two_of_dBL hh (fun n I => dist (yy n I) (M (hh n I))) ν
    (fun _ _ => dist_nonneg) hd ?_
  · refine squeeze_zero (fun _ => dBL_nonneg _ _) (fun n => ?_)
      (by simpa only [mul_zero, add_zero] using havg.add (hd.const_mul (‖M‖ + 1)))
    calc dBL (bootLaw n (yy n)) (ν.map M)
        ≤ dBL (unifLaw (yy n)) (unifLaw fun I => M (hh n I)) +
            dBL (unifLaw fun I => M (hh n I)) (ν.map M) := dBL_triangle _ _ _
      _ ≤ (Fintype.card (Fin n → Fin n) : ℝ)⁻¹ * ∑ I, min 2 (dist (yy n I) (M (hh n I))) +
            (‖M‖ + 1) * dBL (unifLaw (hh n)) ν :=
          add_le_add (dBL_unifLaw_le _ _) (dBL_unifLaw_clm_le M (hh n) ν)
  · intro mk w y hm0 hmk hy
    -- the sample means along the subsequence
    have hmeank : Tendsto (fun k => sampleMean x (mk k)) atTop (𝓝 m) := hmean.comp hmk
    have hs : Tendsto (fun k => (√(mk k : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hmk))
    have hy1 : Tendsto (fun k => hh (mk k) (w k) 1) atTop (𝓝 (y 1)) :=
      ((continuous_eval_const (1 : unitInterval)).tendsto y).comp hy
    have hstar : Tendsto (fun k => sampleMean (resample x (mk k) (w k)) (mk k)) atTop
        (𝓝 m) := by
      have h1 : Tendsto (fun k => sampleMean x (mk k) + (√(mk k : ℝ))⁻¹ * hh (mk k) (w k) 1)
          atTop (𝓝 (m + 0 * y 1)) := hmeank.add (hs.mul hy1)
      rw [zero_mul, add_zero] at h1
      refine h1.congr fun k => ?_
      have hsq : √(mk k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hm0 k)).ne'
      simp only [hhh, bootIqProcC_one (hm0 k)]
      rw [← mul_assoc, inv_mul_cancel₀ hsq, one_mul]
      ring
    have hLk : Tendsto (fun k => empLorenzC x (mk k)) atTop (𝓝 L) := hL.comp hmk
    have hlim : Tendsto (fun k => (sampleMean (resample x (mk k) (w k)) (mk k))⁻¹ •
        (hh (mk k) (w k) - hh (mk k) (w k) 1 • empLorenzC x (mk k))) atTop
        (𝓝 (m⁻¹ • (y - y 1 • L))) :=
      (hstar.inv₀ hm).smul (hy.sub (hy1.smul hLk))
    have hyk : Tendsto (fun k => yy (mk k) (w k)) atTop (𝓝 (M y)) := by
      rw [hM]
      refine hlim.congr' ?_
      filter_upwards [hmeank.eventually_ne hm, hstar.eventually_ne hm] with k h1 h2
      exact (bootLorenzC_eq (hm0 k) h1 h2).symm
    have hMk : Tendsto (fun k => M (hh (mk k) (w k))) atTop (𝓝 (M y)) :=
      (M.continuous.tendsto y).comp hy
    simpa using hyk.dist hMk

/-! ### The theorem -/

section Process

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℝ} {X : ℕ → Ω → ℝ}

/-- Almost surely `GL_n → GL` uniformly on `[0, 1]`, under `E|X| < ∞`. -/
theorem ae_tendsto_empIntQuantileC (hX : IIDSample μ P X) (hint : Integrable id μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => empIntQuantileC (fun i => X i ω) n) atTop
      (𝓝 (intQuantileFnC (cdf μ))) := by
  have := hX.isProbabilityMeasure
  set hF := isIntegrableCDF_cdf hint
  filter_upwards [ae_all_inSupport hX hint, ae_tendsto_primEmb_admEmpCdf hX hint]
    with ω hω hgc
  rw [tendsto_iff_norm_sub_tendsto_zero] at hgc ⊢
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hgc
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [admEmpCdf_of_good _ hn hω]
  exact norm_sub_le_norm_prim_sub hF (isAdmissibleCDF_empCdf hω hn).1 _ _ (fun u => rfl)
    (fun u => intQuantileFnC_apply hF u)

/-- Almost surely `L̂_n → L` uniformly on `[0, 1]`, under `E|X| < ∞` and `E X ≠ 0`. Nonnegativity
of `X` is not used. -/
theorem ae_tendsto_empLorenzC (hX : IIDSample μ P X) (hint : Integrable id μ)
    (hμ : ∫ x, x ∂μ ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n => empLorenzC (fun i => X i ω) n) atTop (𝓝 (lorenzC μ)) := by
  have := hX.isProbabilityMeasure
  set m := ∫ x, x ∂μ with hmdef
  filter_upwards [ae_tendsto_sampleMean hX hint, ae_tendsto_empIntQuantileC hX hint]
    with ω h2 h3
  have hlim : Tendsto (fun n => (sampleMean (fun i => X i ω) n)⁻¹ •
      empIntQuantileC (fun i => X i ω) n) atTop (𝓝 (m⁻¹ • intQuantileFnC (cdf μ))) :=
    (h2.inv₀ hμ).smul h3
  have e : lorenzC μ = m⁻¹ • intQuantileFnC (cdf μ) := by
    rw [lorenzC, lorenzFnC, intQuantileFn_cdf_one hint]
  rw [e]
  refine hlim.congr' ?_
  filter_upwards [h2.eventually_ne hμ] with n hn
  simp only [empLorenzC, hn, ↓reduceIte]

/-- **The bootstrap for the Lorenz process in the uniform norm.** Under `E X² < ∞`, `E X ≠ 0`
and continuity of `Q` on `(0, 1)`, with `ν` the limit law of `𝕃_n` in `C([0, 1])` (the law of
`(W - W(1) L)/E X`, `lorenzMapC`), `d_BL(𝓛^*(𝕃_n^*), ν) → 0` almost surely. -/
theorem lorenz_bootstrap_uniform
 (hX : IIDSample μ P X) (hμ : ∫ x, x ∂μ ≠ 0)
    (h2 : MemLp id 2 μ) (hQ : ContinuousOn (quantileFn (cdf μ)) (Ioo 0 1)) :
    ∃ ν : Measure C(unitInterval, ℝ), ∃ _ : IsGaussian ν,
      TendstoInDistribution (fun n ω => lorenzProcC μ (fun i => X i ω) n) atTop id
        (fun _ => P) ν ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => dBL (bootLaw n (bootLorenzC (fun i => X i ω) n)) ν) atTop
        (𝓝 0) := by
  have := hX.isProbabilityMeasure
  have hint : Integrable id μ := h2.integrable one_le_two
  set m := ∫ x, x ∂μ with hmdef
  obtain ⟨νW, hG, hconv, hboot⟩ := bootstrap_uniform hX
    (integrable_zero_of_iidSample hX hint) (memLp_two_zero_of_iidSample hX h2) hQ
  refine ⟨νW.map (lorenzMapC (cdf μ)), inferInstance,
    lorenz_uniform_of_tendsto hX hint hμ hconv, ?_⟩
  filter_upwards [hboot, ae_tendsto_sampleMean hX hint, ae_tendsto_empLorenzC hX hint hμ]
    with ω h1 h2 h3
  exact tendsto_dBL_bootLorenzC_of_pathwise hμ (lorenzMapC (cdf μ))
    (fun w => lorenzMapC_cdf_apply hint w) h2 h3 νW h1

end Process

end QuantileProcess.IntegratedQuantile
