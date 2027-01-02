-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Complex variants of translation covariance and empty-cell estimates in SquareTJ.GlueRef2D.
module

public import FixedU.PlanarLaw
public import SquareTJ.NoReadLaw2D
public import WeakExchange.Thermo
public import WeakExchange.Continuity
public import WeakExchange.PressureLimit
public import WeakExchange.Critical
public import WeakExchange.Absorb
public import WeakExchange.EmptyPrice
public import WeakExchange.ManyCollar
public import WeakExchange.SnapVolume
public import WeakExchange.GluePriceExchange
public import WeakExchange.CellBudget
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.PlanarZ

open Filter Topology MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
lemma boundary_univ_empty (d : Dim) (L : ℕ) [NeZero L] :
    boundary d L (Finset.univ : Region d L) = ∅ := by
  ext e
  simp [boundary]

lemma surfaceEnergy_univ_eq_localGrand {L : ℕ} [NeZero L] (hL : 4 ≤ L) (R m : ℝ) (Ψ : CWave .d2 L) :
    surfaceEnergy .d2 R m Finset.univ Ψ = localGrand .d2 R m Finset.univ Ψ := by
  rw [surface_local_eq .d2 hL, boundary_univ_empty]
  simp


def inSector {L : ℕ} [NeZero L] (h : ℕ) (Φ : CWave .d2 L) :=
  ∀ η, (holes η).card ≠ h → Φ η = 0

/-! ### Part 2: Exact translation covariance of `translateWaveC` -/

section TranslateCovariance

variable {L : ℕ} [NeZero L]

lemma translateGauge_add_const (a b : Sites .d2 L) (X : Finset (Sites .d2 L)) :
    translateGauge (a + b) X * translateGauge b X * translateGauge a (X.image (· + b)) =
      translateGauge (a + b) ∅ * translateGauge b ∅ * translateGauge a ∅ := by
  induction X using Finset.induction_on with
  | empty => simp
  | @insert u S hu ih =>
    have hub : (u + b) ∉ S.image (· + b) := by
      intro hmem
      obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp hmem
      exact hu ((add_right_cancel hvu) ▸ hv)
    rw [Finset.image_insert]
    have hi_ab : translateGauge (a + b) (insert u S) =
        translateGauge (a + b) S * ∏ k ∈ S, (stdSign (Sites .d2 L)).sgn k u * (shiftSignRule (a + b)).sgn k u :=
      JointState.pairGauge_insert (stdSign (Sites .d2 L)) (shiftSignRule (a + b)) hu
    have hi_b : translateGauge b (insert u S) =
        translateGauge b S * ∏ k ∈ S, (stdSign (Sites .d2 L)).sgn k u * (shiftSignRule b).sgn k u :=
      JointState.pairGauge_insert (stdSign (Sites .d2 L)) (shiftSignRule b) hu
    have hi_a : translateGauge a (insert (u + b) (S.image (· + b))) =
        translateGauge a (S.image (· + b)) *
          ∏ k ∈ S.image (· + b), (stdSign (Sites .d2 L)).sgn k (u + b) * (shiftSignRule a).sgn k (u + b) :=
      JointState.pairGauge_insert (stdSign (Sites .d2 L)) (shiftSignRule a) hub
    have hprod :
        (∏ k ∈ S, (stdSign (Sites .d2 L)).sgn k u * (shiftSignRule (a + b)).sgn k u) *
        (∏ k ∈ S, (stdSign (Sites .d2 L)).sgn k u * (shiftSignRule b).sgn k u) *
        (∏ k ∈ S.image (· + b), (stdSign (Sites .d2 L)).sgn k (u + b) * (shiftSignRule a).sgn k (u + b)) = 1 := by
      rw [Finset.prod_image (fun x _ y _ h => add_right_cancel h)]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun k _ => ?_
      change ((stdSign (Sites .d2 L)).sgn k u * (stdSign (Sites .d2 L)).sgn (k + (a + b)) (u + (a + b))) *
        ((stdSign (Sites .d2 L)).sgn k u * (stdSign (Sites .d2 L)).sgn (k + b) (u + b)) *
        ((stdSign (Sites .d2 L)).sgn (k + b) (u + b) * (stdSign (Sites .d2 L)).sgn (k + b + a) (u + b + a)) = 1
      have h1 := (stdSign (Sites .d2 L)).sq_one k u
      have h2 := (stdSign (Sites .d2 L)).sq_one (k + b) (u + b)
      have h3 := (stdSign (Sites .d2 L)).sq_one (k + b + a) (u + b + a)
      have habk : k + (a + b) = k + b + a := by abel
      have habu : u + (a + b) = u + b + a := by abel
      rw [habk, habu]
      set s1 := (stdSign (Sites .d2 L)).sgn k u
      set s2 := (stdSign (Sites .d2 L)).sgn (k + b) (u + b)
      set s3 := (stdSign (Sites .d2 L)).sgn (k + b + a) (u + b + a)
      calc (s1 * s3) * (s1 * s2) * (s2 * s3)
          = (s1 * s1) * (s2 * s2) * (s3 * s3) := by ring
        _ = 1 := by rw [h1, h2, h3]; ring
    rw [hi_ab, hi_b, hi_a]
    calc (translateGauge (a + b) S *
            ∏ k ∈ S, (stdSign (Sites .d2 L)).sgn k u * (shiftSignRule (a + b)).sgn k u) *
          (translateGauge b S *
            ∏ k ∈ S, (stdSign (Sites .d2 L)).sgn k u * (shiftSignRule b).sgn k u) *
          (translateGauge a (S.image (· + b)) *
            ∏ k ∈ S.image (· + b), (stdSign (Sites .d2 L)).sgn k (u + b) * (shiftSignRule a).sgn k (u + b))
        = (translateGauge (a + b) S * translateGauge b S * translateGauge a (S.image (· + b))) *
          ((∏ k ∈ S, (stdSign (Sites .d2 L)).sgn k u * (shiftSignRule (a + b)).sgn k u) *
           (∏ k ∈ S, (stdSign (Sites .d2 L)).sgn k u * (shiftSignRule b).sgn k u) *
           (∏ k ∈ S.image (· + b), (stdSign (Sites .d2 L)).sgn k (u + b) * (shiftSignRule a).sgn k (u + b))) := by ring
      _ = translateGauge (a + b) ∅ * translateGauge b ∅ * translateGauge a ∅ := by
            rw [ih, hprod, mul_one]

/-- Exact composition law for `translateWaveC`: up to a global `±1` sign independent of `η`,
`translateWaveC (a + b) Φ = s • translateWaveC b (translateWaveC a Φ)`. -/
theorem translateWaveC_add_eq_smul (a b : Sites .d2 L) (Φ : CWave .d2 L) :
    ∃ s : ℝ, s * s = 1 ∧
      translateWaveC (a + b) Φ = fun η => (s:ℂ) * translateWaveC b (translateWaveC a Φ) η := by
  let s : ℝ := translateGauge (a + b) ∅ * translateGauge b ∅ * translateGauge a ∅
  have hs : s * s = 1 := by
    dsimp only [s]
    have h1 := translateGauge_sq (a + b) (∅ : Finset (Sites .d2 L))
    have h2 := translateGauge_sq b (∅ : Finset (Sites .d2 L))
    have h3 := translateGauge_sq a (∅ : Finset (Sites .d2 L))
    calc (translateGauge (a + b) ∅ * translateGauge b ∅ * translateGauge a ∅) *
          (translateGauge (a + b) ∅ * translateGauge b ∅ * translateGauge a ∅)
        = (translateGauge (a + b) ∅ * translateGauge (a + b) ∅) *
          (translateGauge b ∅ * translateGauge b ∅) *
          (translateGauge a ∅ * translateGauge a ∅) := by ring
      _ = 1 := by rw [h1, h2, h3]; ring
  refine ⟨s, hs, funext fun η => ?_⟩
  have hc : translateConf a (translateConf b η) = translateConf (a + b) η := by
    funext x; unfold translateConf; congr 1; abel
  have hg := translateGauge_add_const a b (holes η)
  have h1 := translateGauge_sq b (holes η)
  have h2 := translateGauge_sq a ((holes η).image (· + b))
  unfold translateWaveC
  rw [holes_translateConf, hc]
  have hval : translateGauge (a + b) (holes η) =
      s * (translateGauge b (holes η) * translateGauge a ((holes η).image (· + b))) := by
    dsimp only [s]
    rw [← hg]
    calc translateGauge (a + b) (holes η)
        = translateGauge (a + b) (holes η) *
            (translateGauge b (holes η) * translateGauge b (holes η)) *
            (translateGauge a ((holes η).image (· + b)) * translateGauge a ((holes η).image (· + b))) := by
              rw [h1, h2]; ring
      _ = translateGauge (a + b) (holes η) * translateGauge b (holes η) *
            translateGauge a ((holes η).image (· + b)) *
            (translateGauge b (holes η) * translateGauge a ((holes η).image (· + b))) := by ring
  rw [hval]
  simp only [Complex.ofReal_mul, mul_assoc]
  rfl

lemma sector_translateWaveC {h : ℕ} {Φ : CWave .d2 L} (a : Sites .d2 L)
    (hΦ : inSector h Φ) : inSector h (translateWaveC a Φ) := by
  intro η hne
  unfold translateWaveC
  have hcard : (holes (translateConf a η)).card = (holes η).card := by
    rw [holes_translateConf]
    exact Finset.card_image_of_injective _ (fun x y hxy => add_right_cancel hxy)
  have hne' : (holes (translateConf a η)).card ≠ h := by rw [hcard]; exact hne
  rw [hΦ (translateConf a η) hne', mul_zero]

lemma qf_singletMat_translateWaveC (a x y : Sites .d2 L) (Φ : CWave .d2 L) :
    qf (singletMat x y) (translateWaveC a Φ) = qf (singletMat (x + a) (y + a)) Φ := by
  let e : TJConf (Sites .d2 L) ≃ TJConf (Sites .d2 L) :=
    { toFun := translateConf a
      invFun := translateConf (-a)
      left_inv := fun η => funext fun z => by simp [translateConf]
      right_inv := fun η => funext fun z => by simp [translateConf] }
  rw [Crossover.qf_singletMat, Crossover.qf_singletMat]
  unfold Crossover.sngl
  refine Fintype.sum_equiv e _ _ fun η => ?_
  have he : e η = translateConf a η := rfl
  rw [he]
  have hx_iff : η x ≠ none ↔ translateConf a η (x + a) ≠ none := by simp [translateConf]
  have hy_iff : η y ≠ none ↔ translateConf a η (y + a) ≠ none := by simp [translateConf]
  by_cases hxy : η x ≠ none ∧ η y ≠ none
  · rw [ite_eq_left hxy, ite_eq_left ⟨hx_iff.mp hxy.1, hy_iff.mp hxy.2⟩]
    have hholes : holes (swapAt x y η) = holes η := by
      ext z
      simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hzx : z = x
      · subst hzx; rw [Crossover.swapAt_fst]; exact ⟨fun h => (hxy.2 h).elim, fun h => (hxy.1 h).elim⟩
      · by_cases hzy : z = y
        · subst hzy; rw [Crossover.swapAt_snd]; exact ⟨fun h => (hxy.1 h).elim, fun h => (hxy.2 h).elim⟩
        · rw [Crossover.swapAt_of_ne hzx hzy]
    unfold translateWaveC
    rw [hholes]
    have hts : Φ (translateConf a (swapAt x y η)) = Φ (swapAt (x + a) (y + a) (translateConf a η)) := by
      congr 1; exact translateConf_swapAt a x y η
    rw [hts, ← mul_sub, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs,
      show translateGauge a (holes η) ^ 2 = 1 by rw [sq]; exact translateGauge_sq a _, one_mul]
  · rw [ite_eq_right hxy, ite_eq_right (fun h => hxy ⟨hx_iff.mpr h.1, hy_iff.mpr h.2⟩)]

lemma singlets_translateWaveC (a : Sites .d2 L) (Y : Region .d2 L) (Φ : CWave .d2 L) :
    singlets .d2 Y (translateWaveC a Φ) = singlets .d2 (Y.image (· + a)) Φ := by
  unfold singlets
  congr 1
  have hcancel : ∀ u v : Sites .d2 L, u + a = v + a → u = v := fun u v h => by
    have h' := congrArg (· - a) h
    simpa [add_sub_cancel_right] using h'
  have hadj_iff : ∀ x y : Sites .d2 L,
      (torusGraph 2 L).Adj (x + a) (y + a) ↔ (torusGraph 2 L).Adj x y := fun x y => by
    simp only [torusGraph]
    constructor
    · rintro ⟨hne, j, hj | hj⟩
      · refine ⟨fun h => hne (congrArg (· + a) h), j, Or.inl ?_⟩
        exact hcancel _ _ (hj.trans (by abel))
      · refine ⟨fun h => hne (congrArg (· + a) h), j, Or.inr ?_⟩
        exact hcancel _ _ (hj.trans (by abel))
    · rintro ⟨hne, j, hj | hj⟩
      · refine ⟨fun h => hne (hcancel _ _ h), j, Or.inl ?_⟩
        rw [hj]; abel
      · refine ⟨fun h => hne (hcancel _ _ h), j, Or.inr ?_⟩
        rw [hj]; abel
  have hmap : bonds .d2 L (Y.image (· + a)) =
      (bonds .d2 L Y).image (fun e => (e.1 + a, e.2 + a)) := by
    ext ⟨u, v⟩
    simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, hadj⟩
      exact ⟨(x, y), ⟨⟨hx, hy⟩, (hadj_iff x y).mp hadj⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hadj⟩, hEq⟩
      cases hEq; exact ⟨⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, (hadj_iff x y).mpr hadj⟩
  rw [hmap, Finset.sum_image]
  · exact Finset.sum_congr rfl fun e _ => qf_singletMat_translateWaveC a e.1 e.2 Φ
  · intro e₁ _ e₂ _ h
    exact Prod.ext (add_right_cancel (congrArg Prod.fst h))
      (add_right_cancel (congrArg Prod.snd h))

lemma surfaceEnergy_univ_translateWaveC (hL : 4 ≤ L) (R m : ℝ) (a : Sites .d2 L) (Φ : CWave .d2 L) :
    surfaceEnergy .d2 R m Finset.univ (translateWaveC a Φ) =
      surfaceEnergy .d2 R m Finset.univ Φ := by
  rw [surfaceEnergy_univ_eq_localGrand hL, surfaceEnergy_univ_eq_localGrand hL]
  unfold localGrand
  have huniv_img : (Finset.univ : Region .d2 L).image (· + a) = Finset.univ := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨x - a, sub_add_cancel x a⟩
  have hocc : occupation .d2 Finset.univ (translateWaveC a Φ) = occupation .d2 Finset.univ Φ := by
    rw [← Absorb.ZCase.sum_siteOccupation_eq, ← Absorb.ZCase.sum_siteOccupation_eq]
    have hstep : ∑ x : Sites .d2 L, Absorb.ZCase.siteOccupation x (translateWaveC a Φ) =
        ∑ x : Sites .d2 L, Absorb.ZCase.siteOccupation (x + a) Φ :=
      Finset.sum_congr rfl fun x _ => siteOccupation_translateWaveC a x Φ
    exact hstep.trans (Equiv.sum_comp (Equiv.addRight a) (fun x : Sites .d2 L => Absorb.ZCase.siteOccupation x Φ))
  have hnsq : nsq (translateWaveC a Φ) = nsq Φ := nsq_translateWaveC a Φ
  rw [kinetic_translateWaveC, singlets_translateWaveC, hnsq, hocc]
  have huniv_any : ∀ [DecidableEq (Sites .d2 L)],
      (Finset.univ : Region .d2 L).image (· + a) = Finset.univ := by
    intro _
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨x - a, sub_add_cancel x a⟩
  simp_rw [huniv_any]

end TranslateCovariance

/-! ### Part 3: Boundary empty-cell sum bound (`D`) and reference empty-cell fraction (`A`) -/

section EmptyCellBounds

variable {L : ℕ} [NeZero L]

/-- **Boundary empty-cell sum bound (`D` in `Gluing2DEstimate2D`)**:
for any `D.complexAllowed` state `g` and `r ∈ [10, M - 10]`, sums `WeakExchange.empty_price_physical .d2`
over `Q ∈ QO = surfaceCubes .d2 q O_r` via a finite Carathéodory sample of the small-cell
`PartDraw` law, yielding `∑_{Q ∈ QO} V_empty(Q) ≤ B * b * s₁² * |B_r| + C_nb * ∑_{Q ∈ B_r} min(γ₂ Q, s₁²)`. -/
theorem empty_sum_bound_2d :
    ∃ B C_nb : ℝ, 0 < B ∧ 0 < C_nb ∧
      ∀ {L q M r p p₁ l l₁ : ℕ} [NeZero L] [NeZero p] [NeZero p₁]
        (D : Grid .d2 L q) (W : Window) {R w J b τ η C₂ : ℝ}
        (K : Cells .d2 L R w) (_hp : CellParams L p l) (_h2l : 2 * l ≤ q)
        (u : Sites .d2 L → Kind) (g : CWave .d2 L),
        0 < J → R = polaronR .d2 (4 / J) → 0 < R → 1 ≤ w → w ≤ 3 * ((q : ℝ) / R) →
        0 ≤ b → 0 ≤ η → 2 * η ≤ b → 10 ≤ r → r + 10 ≤ M →
        D.complexAllowed J b M u g → nsq g = 1 →
        let O_r := Absorb.outerRegion .d2 L q u r
        let QO := surfaceCubes .d2 q O_r
        let B_r := Absorb.collarBoundary .d2 q O_r
        let s₁ := (q : ℝ) / R
        let Z := Outside.nonVoidZone .d2 L q u
        let β := betaNoRead2DC p l q K τ η Z g
        let V_empty := vEmptyNoRead2DC p l q K τ η Z g
        let γ₂ := fun z => β z + max 0 (Absorb.fiveEnergy .d2 R q g z - C₂ * s₁ ^ 2) +
          D_pos_physC p₁ l₁ q W R g z
        ∑ Q ∈ QO, V_empty Q ≤
          B * b * s₁ ^ 2 * (B_r.card : ℝ) + C_nb * ∑ Q ∈ B_r, min (γ₂ Q) (s₁ ^ 2) := by
  obtain ⟨B, C, hB, hC, hprice⟩ := empty_price_physical .d2
  refine ⟨B, 9 * C, hB, by positivity, ?_⟩
  intro L q M r p p₁ l l₁ _ _ _ D W R w J b τ η C₂ K hp h2l u g
    hJ hRJ hR hw hw3 hb hη h2η hr hrM hg hunit O_r QO B_r s₁ Z β V_empty γ₂
  -- Extract a finite Carathéodory sample exact on the `2 * |corners|` small-cell observables
  -- `untruncEmptyVolume` and `untruncBadCharge` via `WeakExchange.Moments.weighted_law`.
  let φ_C := g
  let obs : (Sites .d2 L ⊕ Sites .d2 L) → PartDraw .d2 L p l →
      (CellIndex .d2 p → Label (Sites .d2 L)) → ℝ
    | Sum.inl a => fun P ω =>
        Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Z ω)
          (partRawPair P φ_C ω) (enlarged .d2 L q a)
    | Sum.inr a => fun P ω =>
        Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Z ω)
          (partRawPair P φ_C ω) (enlarged .d2 L q a)
  have hobs_int : ∀ j P, Integrable (fun ω => partSpinLabelWeight P φ_C ω * obs j P ω)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := by
    intro j P
    cases j with
    | inl a => exact (integrable_part_cube_branch D K hR τ η Z g a P).2.2.2.2.1
    | inr a => exact (integrable_part_cube_branch D K hR τ η Z g a P).2.2.1
  have htot_P : ∀ P : PartDraw .d2 L p l,
      (∫ ω, partSpinLabelWeight P φ_C ω ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) = 1 := by
    intro P
    have h1 := (integral_partSpinLabelWeight P φ_C).2
    have hnsq : nsq φ_C = 1 := by
      unfold nsq φ_C
      simpa [nsq] using hunit
    linarith
  -- Construct a finite sample per `P` and average over `P` (or single finite product law)
  have hper_P : ∀ P : PartDraw .d2 L p l,
      ∃ (nP : ℕ) (νP : Law (Fin nP)) (ωP : Fin nP → CellIndex .d2 p → Label (Sites .d2 L)),
        (∀ i, 0 < partSpinLabelWeight P φ_C (ωP i)) ∧
        (∀ j, νP.mean (fun i => obs j P (ωP i)) =
          ∫ ω, partSpinLabelWeight P φ_C ω * obs j P ω
            ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) := by
    intro P
    obtain ⟨nP, νP, ωP, hpos, hex⟩ := WeakExchange.Moments.weighted_law
      (μ := allMeasure (Sites .d2 L) (CellIndex .d2 p))
      (w := partSpinLabelWeight P φ_C)
      (measurable_partSpinLabelWeight P φ_C)
      (partSpinLabelWeight_nonneg P φ_C)
      (integral_partSpinLabelWeight P φ_C).1 (htot_P P)
      (fun j ω => obs j P ω) (fun j => hobs_int j P)
    exact ⟨nP, νP, ωP, hpos, hex⟩
  choose nP νP ωP hposP hexP using hper_P
  -- Combine over `P : PartDraw .d2 L p l` into one finite law on `Σ P, Fin (nP P)`
  let ι := Σ P : PartDraw .d2 L p l, Fin (nP P)
  let π : Law ι :=
    { weight := fun z => (uniformLaw (PartDraw .d2 L p l)).weight z.1 * (νP z.1).weight z.2
      nonnegative := fun z => mul_nonneg ((uniformLaw _).nonnegative z.1) ((νP z.1).nonnegative z.2)
      total := by
        rw [Fintype.sum_sigma]
        simp_rw [← Finset.mul_sum, (νP _).total, mul_one]
        exact (uniformLaw _).total }
  let pair_z : ι → Pair .d2 L := fun z => partRawPair z.1 φ_C (ωP z.1 z.2)
  let Ω_z : ι → Region .d2 L := fun z => partNoReadRegion τ z.1 Z (ωP z.1 z.2)
  have hπ_mean : ∀ j, π.mean (fun z => obs j z.1 (ωP z.1 z.2)) = partSingleMean2DC p l g (obs j) := by
    intro j
    unfold Law.mean partSingleMean2DC
    dsimp only [π]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun P _ => ?_
    have hmul : ∀ i : Fin (nP P),
        (uniformLaw (PartDraw .d2 L p l)).weight P * (νP P).weight i * obs j P (ωP P i) =
        (uniformLaw (PartDraw .d2 L p l)).weight P * ((νP P).weight i * obs j P (ωP P i)) :=
      fun i => mul_assoc _ _ _
    simp_rw [hmul, ← Finset.mul_sum]
    congr 1
    exact hexP P j
  -- Apply `empty_price_physical .d2` at each `Q ∈ QO`
  have hper_Q : ∀ Q ∈ QO,
      V_empty Q ≤ B * b * s₁ ^ 2 + C * ∑ y ∈ neighborhood .d2 q 1 Q, min (γ₂ y) (s₁ ^ 2) := by
    intro Q hQ
    have hQ_cor : Q ∈ corners .d2 L q := (Finset.mem_filter.mp hQ).1
    have hfull : ∀ z : ι, 0 < π.weight z → ∀ y ∈ neighborhood .d2 q 1 Q,
        1 - b ≤ (pair_z z).cubeOcc D R y := by
      intro z _ y hy
      have hy_B : y ∈ B_r := Finset.mem_biUnion.mpr ⟨Q, hQ, hy⟩
      have hy_cor : y ∈ corners .d2 L q := Absorb.collarBoundary_subset_corners D.divides O_r hy_B
      have hy_full : u y = Kind.full :=
        Absorb.ZCase.full_near_collarBoundary D hr hrM hg hy_B (WeakExchange.mem_neighborhood_self q 2 y)
      have hfit := partRawPair_fits_kind D hJ hg hy_cor z.1 (hposP z.1 z.2)
      rw [hy_full, ← hRJ] at hfit
      exact hfit.1
    have hpr := hprice π D K pair_z Ω_z b (2 * η) C₂ (Absorb.fiveEnergy .d2 R q g) Q
      (fun _ _ => Finset.subset_univ _) hR hw hw3 hb (by positivity) h2η hQ_cor hfull
    have hlhs : π.mean (fun z => K.rawEmptyVolume (2 * η) (pair_z z) (Ω_z z) (enlarged .d2 L q Q)) =
        V_empty Q := hπ_mean (Sum.inl Q)
    have hγ_le : ∀ y, K.physicalCharge π pair_z Ω_z (2 * η) C₂ q (Absorb.fiveEnergy .d2 R q g) y ≤
        γ₂ y := by
      intro y
      unfold Cells.physicalCharge γ₂
      have hβ_eq : π.mean (fun z => K.rawBadCharge (2 * η) (pair_z z) (Ω_z z) (enlarged .d2 L q y)) =
          β y := hπ_mean (Sum.inr y)
      rw [hβ_eq, show Dim.d2.toNat = 2 from rfl]
      linarith [D_pos_physC_nonneg p₁ l₁ q W R g y]
    rw [hlhs] at hpr
    refine hpr.trans ?_
    change B * b * s₁ ^ 2 +
        C * ∑ y ∈ neighborhood .d2 q 1 Q,
          min (K.physicalCharge π pair_z Ω_z (2 * η) C₂ q (Absorb.fiveEnergy .d2 R q g) y) (s₁ ^ 2) ≤
      B * b * s₁ ^ 2 + C * ∑ y ∈ neighborhood .d2 q 1 Q, min (γ₂ y) (s₁ ^ 2)
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) hC.le)
    exact min_le_min_right _ (hγ_le y)
  have hsum_Q := Finset.sum_le_sum hper_Q
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum_Q
  have hQO_sub : QO ⊆ B_r := Absorb.surfaceCubes_subset_collarBoundary O_r
  have hcard_le : (QO.card : ℝ) * (B * b * s₁ ^ 2) ≤ B * b * s₁ ^ 2 * (B_r.card : ℝ) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hQO_sub)) (by positivity)
  -- Double-count `∑_{Q ∈ QO} ∑_{y ∈ neighborhood 1 Q} min(γ₂ y, s₁²) ≤ 9 * ∑_{y ∈ B_r} min(γ₂ y, s₁²)`
  have hγ_nn : ∀ y, 0 ≤ min (γ₂ y) (s₁ ^ 2) := fun y => by
    refine le_min ?_ (sq_nonneg s₁)
    dsimp only [γ₂]
    linarith [betaNoRead2DC_nonneg p l q K τ η Z g y,
      le_max_left (0 : ℝ) (Absorb.fiveEnergy .d2 R q g y - C₂ * s₁ ^ 2),
      D_pos_physC_nonneg p₁ l₁ q W R g y]
  have hdbl : ∑ Q ∈ QO, ∑ y ∈ neighborhood .d2 q 1 Q, min (γ₂ y) (s₁ ^ 2) ≤
      9 * ∑ y ∈ B_r, min (γ₂ y) (s₁ ^ 2) := by
    have h1 : ∑ Q ∈ QO, ∑ y ∈ neighborhood .d2 q 1 Q, min (γ₂ y) (s₁ ^ 2) =
        ∑ y ∈ B_r, ((QO.filter fun Q => y ∈ neighborhood .d2 q 1 Q).card : ℝ) *
          min (γ₂ y) (s₁ ^ 2) := by
      have hrew : ∀ Q ∈ QO, ∑ y ∈ neighborhood .d2 q 1 Q, min (γ₂ y) (s₁ ^ 2) =
          ∑ y ∈ B_r, if y ∈ neighborhood .d2 q 1 Q then min (γ₂ y) (s₁ ^ 2) else 0 := by
        intro Q hQ
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext y; simp only [Finset.mem_filter]
        exact ⟨fun hy => ⟨Finset.mem_biUnion.mpr ⟨Q, hQ, hy⟩, hy⟩, fun h => h.2⟩
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_right ?_ (hγ_nn y)
    have hsub_nb : QO.filter (fun Q => y ∈ neighborhood .d2 q 1 Q) ⊆ neighborhood .d2 q 1 y := by
      intro Q hQ
      obtain ⟨hQO, hyQ⟩ := Finset.mem_filter.mp hQ
      have hQ_cor : Q ∈ corners .d2 L q := (Finset.mem_filter.mp hQO).1
      have hy_cor : y ∈ corners .d2 L q := Absorb.collarBoundary_subset_corners D.divides O_r hy
      rw [Absorb.mem_neighborhood_iff D.positive D.divides hy_cor hQ_cor, Whitney.torusMaxDist_comm]
      exact (Absorb.mem_neighborhood_iff D.positive D.divides hQ_cor hy_cor).mp hyQ
    have hnc := WeakExchange.neighborhood_card (d := .d2) (q := q) (r := 1) y
    have hcard9 : (QO.filter (fun Q => y ∈ neighborhood .d2 q 1 Q)).card ≤ 9 :=
      (Finset.card_le_card hsub_nb).trans (by simpa [Dim.toNat] using hnc)
    exact_mod_cast hcard9
  have hC_dbl := mul_le_mul_of_nonneg_left hdbl hC.le
  linarith [hsum_Q, hcard_le, hC_dbl]

/-- **Deterministic global hole conservation on `K.origins`**:
for any pair `p` on the torus with `Ω ⊆ p.Ω` (`p.Ω = Finset.univ`),
`rhoStar * K.rawEmptyVolume (2*η) p Ω univ ≤ rhoStar * vol(univ) - p.localTrace univ + 2*η * |K.origins| + K.rawBadCharge (2*η) p Ω univ`. -/
lemma global_rawEmptyVolume_le {R w η : ℝ} (hR : 0 < R) (hw : 0 < w) (hη : 0 ≤ η)
    (K : Cells .d2 L R w) (p : Pair .d2 L) (Ω : Region .d2 L) (hΩ : Ω ⊆ p.Ω) :
    rhoStarConst .d2 * K.rawEmptyVolume η p Ω Finset.univ ≤
      rhoStarConst .d2 * vol .d2 R (Finset.univ : Region .d2 L) - p.localTrace Finset.univ +
      η * (K.origins.card : ℝ) + K.rawBadCharge η p Ω Finset.univ := by
  open Classical in
  have hinside_univ : K.inside (Finset.univ : Region .d2 L) = K.origins := by
    ext z; simp [Cells.inside]
  have hdisj : (K.origins : Set (Sites .d2 L)).PairwiseDisjoint K.box := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint (K.box c₁) (K.box c₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hc₁ with ⟨z₁, hz₁, rfl⟩
    rcases Finset.mem_image.mp hc₂ with ⟨z₂, hz₂, rfl⟩
    have h1 : x - K.offset ∈ cube K.k z₁ := by
      simp only [Cells.box, cube, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ ⊢
      intro j; convert hx₁ j using 2; simp only [Pi.sub_apply, Pi.add_apply]; ring
    have h2 : x - K.offset ∈ cube K.k z₂ := by
      simp only [Cells.box, cube, Finset.mem_filter, Finset.mem_univ, true_and] at hx₂ ⊢
      intro j; convert hx₂ j using 2; simp only [Pi.sub_apply, Pi.add_apply]; ring
    have heq := Whitney.eq_cornerOf_of_mem_cube K.divides hz₁ h1
    have heq2 := Whitney.eq_cornerOf_of_mem_cube K.divides hz₂ h2
    exact hne (by rw [heq.trans heq2.symm])
  have hcov : K.origins.biUnion K.box = Finset.univ := GluePrice.cells_origins_biUnion_box K
  have hvol_sum : ∑ z ∈ K.origins, vol .d2 R (K.box z) = vol .d2 R (Finset.univ : Region .d2 L) := by
    unfold vol
    rw [← Finset.sum_div, ← Nat.cast_sum, ← Finset.card_biUnion hdisj, hcov]
  have htr_sum : ∑ z ∈ K.origins, p.localTrace (K.box z) = p.localTrace Finset.univ := by
    unfold Pair.localTrace
    rw [← Finset.sum_biUnion hdisj, hcov]
  have hcell : ∀ z ∈ K.origins,
      p.localTrace (K.box z) +
        (if p.emptyAt Ω R η (K.large z) then rhoStarConst .d2 * vol .d2 R (K.box z) else 0) ≤
      rhoStarConst .d2 * vol .d2 R (K.box z) + η +
        (if p.badAt Ω R η (K.large z) then 1 + p.localTrace (K.large z) else 0) := by
    intro z _
    have hKL : K.box z ⊆ K.large z := K.box_subset_large hR hw z
    have htr_mono : p.localTrace (K.box z) ≤ p.localTrace (K.large z) := p.localTrace_mono hKL
    have hvol_nn : 0 ≤ rhoStarConst .d2 * vol .d2 R (K.box z) := by
      unfold vol; have := Sec1.rhoStarConst_pos .d2; positivity
    by_cases hemp : p.emptyAt Ω R η (K.large z)
    · have hnbad : ¬ p.badAt Ω R η (K.large z) := fun hb => hb.2 hemp
      rw [ite_eq_left hemp, ite_eq_right hnbad]
      linarith [htr_mono.trans hemp.2]
    · rw [ite_eq_right hemp, add_zero]
      by_cases hfull : p.fullAt Ω R η (K.large z)
      · have hnbad : ¬ p.badAt Ω R η (K.large z) := fun hb => hb.1 hfull
        rw [ite_eq_right hnbad, add_zero]
        have habs := abs_le.mp (p.full_cell_gamma_sub_rhoStar_abs_le hR hKL
          (p.full_of_fullAt hΩ hR hfull) (g := fun _ => 1) (fun _ _ => zero_le_one) (fun _ _ => le_rfl))
        have h1 : (∑ x ∈ K.box z, (1 : ℝ) * ∑ s : Fin 2, (p.Γ (x, s) (x, s)).re) = p.localTrace (K.box z) := by
          unfold Pair.localTrace; simp
        have h2 : (rhoStarConst .d2 / R ^ Dim.d2.toNat) * (∑ _x ∈ K.box z, (1 : ℝ)) =
            rhoStarConst .d2 * vol .d2 R (K.box z) := by
          unfold vol; simp; ring
        rw [h1, h2] at habs
        linarith
      · have hbad : p.badAt Ω R η (K.large z) := ⟨hfull, hemp⟩
        rw [ite_eq_left hbad]
        linarith
  have hsum := Finset.sum_le_sum hcell
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    htr_sum, ← Finset.mul_sum, hvol_sum, Finset.sum_const, nsmul_eq_mul, mul_comm] at hsum
  have hemp_eq : ∑ z ∈ K.origins,
      (if p.emptyAt Ω R η (K.large z) then rhoStarConst .d2 * vol .d2 R (K.box z) else 0) =
      rhoStarConst .d2 * K.rawEmptyVolume η p Ω Finset.univ := by
    unfold Cells.rawEmptyVolume
    rw [hinside_univ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  have hbad_eq : ∑ z ∈ K.origins,
      (if p.badAt Ω R η (K.large z) then 1 + p.localTrace (K.large z) else 0) =
      K.rawBadCharge η p Ω Finset.univ := by
    unfold Cells.rawBadCharge
    rw [hinside_univ]
  linarith [hsum, hemp_eq, hbad_eq]

end EmptyCellBounds

end SquareTJ.PlanarZ
