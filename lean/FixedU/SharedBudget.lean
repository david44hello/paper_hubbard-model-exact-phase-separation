-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Additional common-scale forms of the [J] estimates (c5163b4e).
module

public import WeakExchange.ScaleTest
public import WeakExchange.AbsorbBudget
import all WeakExchange.BalancedLimit
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.Balanced
open Filter Topology HubbardCoexistence HubbardFerro HubbardFerro.Excess HubbardSurface MeasureTheory
open HubbardTexture (TorMom)
theorem exists_balanced_scale_with (d : Dim) (T : ScaleTest) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ (s m : ℝ → ℕ) (R₀ : ℝ),
        T.passes n s ∧ 1 ≤ R₀ ∧
        (∀ R, s R = 2 ^ m R) ∧
        (∀ R, 1 ≤ s R) ∧
        Tendsto s atTop atTop ∧
        Tendsto (fun R : ℝ => (s R : ℝ)) atTop atTop ∧
        Tendsto (fun R : ℝ => ((2 ^ n * s R : ℕ) : ℝ) / R) atTop (𝓝 0) ∧
        SlowScale n s ∧
        Tendsto (fun R : ℝ => R ^ 2 * balancedMu d R n (s R)) atTop (𝓝 (kappaConst d)) ∧
        (∀ μ : ℝ → ℝ, (∀ᶠ R in atTop, balanced d R (μ R) n (s R)) →
          Tendsto (fun R : ℝ => R ^ 2 * μ R) atTop (𝓝 (kappaConst d))) ∧
        Tendsto (fun R : ℝ => R ^ d.toNat * fermiRho d n (s R) (balancedMu d R n (s R)))
          atTop (𝓝 (rhoStarConst d)) ∧
        ∀ (R μ θ : ℝ), R₀ ≤ R → θ ≤ thetaVal d →
          balanced d R μ n (s R) →
          0 < μ ∧ kappaConst d / 2 ≤ R ^ 2 * μ ∧ R ^ 2 * μ ≤ 2 * kappaConst d ∧
          ∀ (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ)
            (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
            (∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) →
            IsAdmissibleGamma Ω χ Γ →
            c * integratedDefect d R μ n (s R) Ω χ Γ ≤
              latticeEnergy d R μ θ n (s R) Ω χ Γ := by
  obtain ⟨c, hc, h41⟩ := lemma_4_1 d
  refine ⟨c, hc, fun n hn => ?_⟩
  obtain ⟨η₄₁, hη₄₁, h41n⟩ := h41 n hn
  have hasymp : ∀ k : ℕ, ∃ η_a : ℝ, 0 < η_a ∧
      ∀ η : ℝ, 0 < η → η ≤ η_a → ∃ μ_a : ℝ, 0 < μ_a ∧
        ∀ (μ : ℝ) (s : ℕ), 0 < μ → μ ≤ μ_a → 1 ≤ s →
          η / 2 ≤ Real.sqrt μ * (2 ^ n * s) → Real.sqrt μ * (2 ^ n * s) ≤ η →
          |fermiRho d n s μ - fermiDensity d μ| ≤
            (1 / ((k : ℝ) + 1)) * fermiDensity d μ := by
    intro k
    obtain ⟨η_a, hη_a, ha⟩ :=
      fermi_rho_and_negE_asymp d n hn (ε := 1 / ((k : ℝ) + 1)) (by positivity)
    refine ⟨η_a, hη_a, fun η hη hηle => ?_⟩
    obtain ⟨μ_a, hμ_a, ha'⟩ := ha η hη hηle
    exact ⟨μ_a, hμ_a, fun μ s hμ hμle hs h1 h2 => (ha' μ s hμ hμle hs h1 h2).1⟩
  choose η_a hη_a h_a_rest using hasymp
  let η_bound : ℕ → ℝ := fun k => min η₄₁ (η_a k)
  have hη_bound : ∀ k, 0 < η_bound k := fun k => lt_min hη₄₁ (hη_a k)
  have hμ_ex : ∀ (k : ℕ) (η : ℝ), ∃ μ₀ : ℝ,
      0 < η → η ≤ η_bound k → 0 < μ₀ ∧
        (∀ (μ R θ : ℝ) (s : ℕ), 0 < μ → μ ≤ μ₀ → 1 ≤ R → θ ≤ thetaVal d → 1 ≤ s →
          η / 2 ≤ Real.sqrt μ * (2 ^ n * s) → Real.sqrt μ * (2 ^ n * s) ≤ η →
          kappaConst d / 2 ≤ R ^ 2 * μ → R ^ 2 * μ ≤ 2 * kappaConst d →
          balanced d R μ n s →
          ∀ (Ω : Finset (Lattice d)) (χ : Lattice d → Fin 2 → ℂ)
            (Γ : Matrix (↥Ω × Fin 2) (↥Ω × Fin 2) ℂ),
            (∀ x ∈ Ω, ∑ i : Fin 2, ‖χ x i‖ ^ 2 = 1) →
            IsAdmissibleGamma Ω χ Γ →
            c * integratedDefect d R μ n s Ω χ Γ ≤ latticeEnergy d R μ θ n s Ω χ Γ) ∧
        (∀ (μ : ℝ) (s : ℕ), 0 < μ → μ ≤ μ₀ → 1 ≤ s →
          η / 2 ≤ Real.sqrt μ * (2 ^ n * s) → Real.sqrt μ * (2 ^ n * s) ≤ η →
          |fermiRho d n s μ - fermiDensity d μ| ≤
            (1 / ((k : ℝ) + 1)) * fermiDensity d μ) := by
    intro k η
    by_cases h : 0 < η ∧ η ≤ η_bound k
    · obtain ⟨μ₁, hμ₁, hm₁⟩ := h41n η h.1 (h.2.trans (min_le_left _ _))
      obtain ⟨μ₂, hμ₂, hm₂⟩ := h_a_rest k η h.1 (h.2.trans (min_le_right _ _))
      refine ⟨min μ₁ μ₂, fun _ _ => ⟨lt_min hμ₁ hμ₂, ?_, ?_⟩⟩
      · intro μ R θ s hμ hμle
        exact hm₁ μ R θ s hμ (hμle.trans (min_le_left _ _))
      · intro μ s hμ hμle
        exact hm₂ μ s hμ (hμle.trans (min_le_right _ _))
    · exact ⟨1, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose μ_bound hμ_spec using hμ_ex
  -- Add the tests at the same annulus sizes as the dispersion estimates.
  have hex (k : ℕ) (η : ℝ) : ∃ u : ℝ, 0 < u ∧ (0 < η →
      ∀ (R μ : ℝ) (s : ℕ), 1 ≤ R → 0 < μ → μ ≤ u →
        kappaConst d / 2 ≤ R^2 * μ → R^2 * μ ≤ 2 * kappaConst d →
        η/2 ≤ Real.sqrt μ * (2^n * s) → T.holds n k R s) := by
    by_cases hη : 0 < η
    · obtain ⟨u,hu,h⟩ := T.threshold d hn k hη
      exact ⟨u,hu,fun _ => h⟩
    · exact ⟨1,one_pos,fun e => (hη e).elim⟩
  choose u hu htest using hex
  obtain ⟨s, m, hsm, hs_ge1, hs_top, hs_real_top, hstop_zero, hslow, hbalMu_lim, hbal_any_lim, hdiag⟩ :=
    exists_dyadic_balanced_scale d hn η_bound hη_bound (fun k η => min (μ_bound k η) (u k η))
      (fun k η h1 h2 => lt_min (hμ_spec k η h1 h2).1 (hu k η))
  have hpass : T.passes n s := by
    intro k
    obtain ⟨r,hr,h⟩ := hdiag k
    filter_upwards [eventually_ge_atTop r] with R hR
    have hrR := hr.trans hR
    obtain ⟨hm,h₁,h₂,η,he,_,_,hu',hw,_⟩ :=
      h R _ hR (balanced_balancedMu d (zero_lt_one.trans_le hrR) n (s R))
    exact htest k η he R _ _ hrR hm (le_min_iff.mp hu').2 h₁ h₂ hw
  obtain ⟨R₀, hR₀, hdiag0⟩ := hdiag 0
  -- Convergence of `R^d * fermiRho d n (s R) (balancedMu d R n (s R)) → rhoStarConst d`
  have hrho_lim : Tendsto (fun R : ℝ => R ^ d.toNat * fermiRho d n (s R) (balancedMu d R n (s R)))
      atTop (𝓝 (rhoStarConst d)) := by
    have hκ := Sec1.kappaConst_pos d
    have hdens_cont : ContinuousAt (fermiDensity d) (kappaConst d) := by
      unfold fermiDensity
      exact continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hκ.ne'))
    have hdens_lim : Tendsto (fun R : ℝ => fermiDensity d (R ^ 2 * balancedMu d R n (s R)))
        atTop (𝓝 (rhoStarConst d)) := by
      unfold rhoStarConst
      exact hdens_cont.tendsto.comp hbalMu_lim
    have hdiff_zero : Tendsto (fun R : ℝ =>
        R ^ d.toNat * fermiRho d n (s R) (balancedMu d R n (s R)) -
          fermiDensity d (R ^ 2 * balancedMu d R n (s R))) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hρ_pos := Sec1.rhoStarConst_pos d
      obtain ⟨k, hk⟩ : ∃ k : ℕ, (2 * rhoStarConst d) / ((k : ℝ) + 1) < ε := by
        obtain ⟨k, hk⟩ := exists_nat_gt (2 * rhoStarConst d / ε)
        refine ⟨k, ?_⟩
        rw [div_lt_iff₀ (by positivity)]
        have hk' := (div_lt_iff₀ hε).mp hk
        linarith
      obtain ⟨R_k, hR_k, hdiag_k⟩ := hdiag k
      have hev_dens := hdens_lim.eventually (gt_mem_nhds (by linarith : rhoStarConst d < 2 * rhoStarConst d))
      filter_upwards [eventually_ge_atTop R_k, hev_dens] with R hR hdens_lt
      have hRpos : 0 < R := lt_of_lt_of_le one_pos (hR_k.trans hR)
      have hb := balanced_balancedMu d hRpos n (s R)
      obtain ⟨hμ_pos, _, _, η, hη_pos, hη_le, _, hμ_le, hw_lo, hw_hi⟩ := hdiag_k R _ hR hb
      have has := (hμ_spec k η hη_pos hη_le).2.2 _ (s R) hμ_pos (le_min_iff.mp hμ_le).1 (hs_ge1 R) hw_lo hw_hi
      have hRd : 0 < R ^ d.toNat := pow_pos hRpos _
      have hmul : |R ^ d.toNat * fermiRho d n (s R) (balancedMu d R n (s R)) -
          fermiDensity d (R ^ 2 * balancedMu d R n (s R))| ≤
          1 / ((k : ℝ) + 1) * fermiDensity d (R ^ 2 * balancedMu d R n (s R)) := by
        calc |R ^ d.toNat * fermiRho d n (s R) (balancedMu d R n (s R)) -
                fermiDensity d (R ^ 2 * balancedMu d R n (s R))|
            = R ^ d.toNat * |fermiRho d n (s R) (balancedMu d R n (s R)) -
                fermiDensity d (balancedMu d R n (s R))| := by
              rw [← rescaled_fermiDensity d hRpos hμ_pos, ← mul_sub, abs_mul, abs_of_pos hRd]
          _ ≤ R ^ d.toNat * (1 / ((k : ℝ) + 1) * fermiDensity d (balancedMu d R n (s R))) :=
              mul_le_mul_of_nonneg_left has hRd.le
          _ = 1 / ((k : ℝ) + 1) * fermiDensity d (R ^ 2 * balancedMu d R n (s R)) := by
              rw [← rescaled_fermiDensity d hRpos hμ_pos]
              ring
      rw [Real.dist_eq, sub_zero]
      have hle2 : 1 / ((k : ℝ) + 1) * fermiDensity d (R ^ 2 * balancedMu d R n (s R)) <
          (2 * rhoStarConst d) / ((k : ℝ) + 1) := by
        rw [one_div_mul_eq_div]
        exact div_lt_div_of_pos_right hdens_lt (by positivity)
      exact lt_of_le_of_lt hmul (lt_trans hle2 hk)
    simpa using hdiff_zero.add hdens_lim
  refine ⟨s, m, R₀, hpass, hR₀, hsm, hs_ge1, hs_top, hs_real_top, hstop_zero, hslow, hbalMu_lim, hbal_any_lim,
    hrho_lim, fun R μ θ hR hθ hb => ?_⟩
  obtain ⟨hμ_pos, hk₁, hk₂, η, hη_pos, hη_le, _, hμ_le, hw₁, hw₂⟩ := hdiag0 R μ hR hb
  refine ⟨hμ_pos, hk₁, hk₂, fun Ω χ Γ hχ hΓ => ?_⟩
  exact (hμ_spec 0 η hη_pos hη_le).2.1 μ R θ (s R) hμ_pos (le_min_iff.mp hμ_le).1 (hR₀.trans hR) hθ (hs_ge1 R)
    hw₁ hw₂ hk₁ hk₂ hb Ω χ Γ hχ hΓ


end WeakExchange.Balanced

namespace WeakExchange.Period
open HubbardCoexistence HubbardFerro HubbardSurface Filter Topology
open scoped Matrix

variable {d : Dim} {L q : ℕ} [NeZero L] {R w μ : ℝ}


theorem balanced_periods_with (d : Dim) (T : Balanced.ScaleTest) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ s m : ℝ → ℕ, T.passes n s ∧ (∀ R, s R = 2 ^ m R) ∧ (∀ R, 1 ≤ s R) ∧
        Tendsto s atTop atTop ∧ Tendsto (fun R : ℝ => ((2^n*s R:ℕ):ℝ)/R) atTop (𝓝 0) ∧
        Balanced.SlowScale n s ∧
        Tendsto (fun R : ℝ => R^2 * Balanced.balancedMu d R n (s R)) atTop (𝓝 (kappaConst d)) ∧
        Tendsto (fun R : ℝ => R^d.toNat * fermiRho d n (s R) (Balanced.balancedMu d R n (s R)))
          atTop (𝓝 (rhoStarConst d)) ∧
        ∀ᶠ R : ℝ in atTop, ∀ (μ : ℝ) (W : Window), W.n = n → W.s = s R →
          1-thetaVal d ≤ W.α → balanced d R μ W.n W.s →
          ∀ {L : ℕ} [NeZero L] (p : Pair d L) (t : Sites d L), buffered p t W.stop →
          c * integratedDefect d R μ W.n W.s (liftSet t p.Ω) (liftSpin p t) (liftGamma p t) ≤
            p.excess W R μ Finset.univ := by
  obtain ⟨c,hc,h⟩ := Balanced.exists_balanced_scale_with d T
  refine ⟨c,hc,?_⟩
  intro n hn
  obtain ⟨s,m,R₀,hpass,_,hs,hs',ht,_,hm,hl,hk,_,hρ,he⟩ := h n hn
  refine ⟨s,m,hpass,hs,hs',ht,hm,hl,hk,hρ,?_⟩
  filter_upwards [eventually_ge_atTop R₀] with R hR
  intro μ W h₁ h₂ hα hb L _ p t hbuf
  refine le_trans ?_ (energy_lift_le hbuf hα R μ)
  rw [h₁,h₂] at hb ⊢
  exact (he R μ (thetaVal d) hR le_rfl hb).2.2.2 _ _ _
    (fun x _ => liftSpin_unit p t x) (lift_admissible p t)


theorem torus_prices_with (d : Dim) (T : Balanced.ScaleTest) :
    ∃ C₂ c b₀ cp : ℝ, 0 < C₂ ∧ 0 < c ∧ 0 < b₀ ∧ b₀ ≤ 1/8 ∧ 0 < cp ∧
    ∃ s : ℕ → ℝ → ℕ, (∀ n : ℕ, 1 ≤ n →
      T.passes n (s n) ∧ Balanced.SlowScale n (s n) ∧ Tendsto (s n) atTop atTop ∧
      Tendsto (fun R : ℝ => ((2^n*s n R:ℕ):ℝ)/R) atTop (𝓝 0) ∧
      (∀ R, ∃ m : ℕ, s n R = 2^m) ∧
      Tendsto (fun R : ℝ => R^2 * Balanced.balancedMu d R n (s n R)) atTop (𝓝 (kappaConst d)) ∧
      Tendsto (fun R : ℝ => R^d.toNat * fermiRho d n (s n R) (Balanced.balancedMu d R n (s n R)))
        atTop (𝓝 (rhoStarConst d))) ∧
    ∀ b : ℝ, 0 < b → b ≤ b₀ → ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ η w : ℝ, 0 < η → η ≤ η₀ → 1 ≤ w →
    ∃ c₀ S : ℝ, 0 < c₀ ∧ 1 ≤ S ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ᶠ R : ℝ in atTop, ∀ (μ : ℝ) (W : Window), W.n = n → W.s = s n R →
      1 - thetaVal d ≤ W.α → balanced d R μ W.n W.s →
    ∀ q : ℕ, 0 < q → S ≤ (q:ℝ)/R → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (p : Pair d L) (K : Cells d L R w) (D : Grid d L q),
      let T := budget p K W μ η C₂ c₀ q
      Pays p D R cp b T ∧
      (∀ a, c₀ * p.gammaCube W R η C₂ q K.k K.large a ≤ T a) ∧
      c * (∑ a ∈ corners d L q, T a) ≤ p.excess W R μ Finset.univ +
        ε * ((torusSites d L:ℝ)/R^d.toNat) := by
  obtain ⟨C₂,c,b₀,cp,hC,hc,hb₀,hb₀',hcp,h⟩ := cut_prices d
  obtain ⟨e,he,hp⟩ := balanced_periods_with d T
  choose σ m hpass hpow hpos ht hm hslow hk hρ hper using hp
  let s := fun (n : ℕ) (R : ℝ) => if hn : 1 ≤ n then σ n hn R else 1
  refine ⟨C₂,e*c/2,b₀,cp/2,hC,by positivity,hb₀,hb₀',by positivity,s,?_,?_⟩
  · intro n hn
    have heq : s n = σ n hn := funext fun _ => dite_eq_left hn
    rw [heq]
    exact ⟨hpass n hn,hslow n hn,ht n hn,hm n hn,fun R => ⟨m n hn R,hpow n hn R⟩,hk n hn,hρ n hn⟩
  intro b hb hb'
  obtain ⟨η₀,hη₀,hη⟩ := h b hb hb'
  refine ⟨η₀,hη₀,?_⟩
  intro η w hηp hη' hw
  obtain ⟨c₀,R₀,u,S,h₀,hr,hu,hS,hcut⟩ := hη η w hηp hη' hw
  refine ⟨c₀,S,h₀,hS,?_⟩
  intro n hn
  filter_upwards [eventually_ge_atTop R₀,hper n hn,
    (hm n hn).eventually (gt_mem_nhds (lt_min hu one_pos))] with R hR hperiod hmesh
  intro μ W h₁ h₂ hα hbal q hq hs ε hε
  have hR' : 0 < R := by linarith
  have hμ := Balanced.pos_of_balanced d hR' hbal
  have hw' : 0 < w := by linarith
  have hs' : W.s = σ n hn R := h₂.trans (dite_eq_left hn)
  have hu' : (W.stop:ℝ)/R ≤ min u 1 := by
    rw [Window.stop,h₁,hs']
    exact hmesh.le
  have hwstop : (W.stop:ℝ) ≤ 40*w*R := by
    have hi := (div_le_iff₀ hR').mp (le_min_iff.mp hu').2
    nlinarith
  filter_upwards [eventually_ge_atTop (3*q),thickness_large hR' (40*w*R),
    goodShifts_large d hR' hw'.le hq (by norm_num : (0:ℝ)<1/4),
    Pair.torus_transfer d hR' hμ.le hε] with L hL hth hfreq htransfer
  intro _ p K D T
  let f := faceCut d L R
  have hf := faceCut_range d L R
  have hout : ∀ x ∉ Pair.strip d L (Pair.thickness R L), f x = 1 :=
    fun x hx => ite_eq_right hx
  have hgood (a : Sites d L) : frequent (goodShifts d R w q f a) := by
    unfold frequent
    rw [Phys.card_site]
    exact hfreq f hout a
  have hbuf (t : Sites d L) : buffered (p.translateCut f hf t) t (40*w*R) :=
    buffered_cut p t hth f hf (fun _ hx => ite_eq_left hx)
  have hpc (t : Sites d L) := hcut R μ W hR (le_min_iff.mp hu').1 hbal
    (p.translateCut f hf t) t K D hL hs (hbuf t)
  refine ⟨mean_pays p K D hf hR' hw h₀ hcp hb hgood (fun t => (hpc t).1),
    fun a => gamma_le_mean p K W μ η C₂ c₀ hf hR' hw a (hgood a),?_⟩
  refine mean_sum p K W μ η C₂ hf hR' h₀ hgood (mul_pos he hc) ?_
  intro t
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hpc t).2 he.le).trans
    ((hperiod μ W h₁ hs' hα hbal _ t ((hbuf t).mono hwstop)).trans
      (htransfer W p f hf hout t))


end WeakExchange.Period

namespace WeakExchange.Absorb
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface Filter Topology

/-- One common grid of cells with zero offset is used for all spin labels.
The threshold C₂ can be increased after obtaining the fixed floor. -/
theorem torus_cube_budgets_with (d : Dim) (T : Balanced.ScaleTest) :
    ∃ C₂ c b₀ cp : ℝ, 0 < C₂ ∧ 0 < c ∧ 0 < b₀ ∧ b₀ ≤ 1/8 ∧ 0 < cp ∧
    ∃ s : ℕ → ℝ → ℕ, (∀ n : ℕ, 1 ≤ n →
      T.passes n (s n) ∧ Balanced.SlowScale n (s n) ∧ Tendsto (s n) atTop atTop ∧
      Tendsto (fun R : ℝ => ((2^n*s n R:ℕ):ℝ)/R) atTop (𝓝 0) ∧
      (∀ R, ∃ m : ℕ, s n R = 2^m) ∧
      Tendsto (fun R : ℝ => R^2 * Balanced.balancedMu d R n (s n R)) atTop (𝓝 (kappaConst d)) ∧
      Tendsto (fun R : ℝ => R^d.toNat * fermiRho d n (s n R) (Balanced.balancedMu d R n (s n R)))
        atTop (𝓝 (rhoStarConst d))) ∧
    ∀ b : ℝ, 0 < b → b ≤ b₀ → ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ η w : ℝ, 0 < η → η ≤ η₀ → 1 ≤ w →
    ∃ c₀ S : ℝ, 0 < c₀ ∧ 1 ≤ S ∧ ∀ n : ℕ, 1 ≤ n →
    ∀ᶠ R : ℝ in atTop, ∀ (μ : ℝ) (W : Window), W.n = n → W.s = s n R →
      1 - thetaVal d ≤ W.α → balanced d R μ W.n W.s →
    ∀ q : ℕ, 0 < q → S ≤ (q:ℝ)/R → ∀ ε : ℝ, 0 < ε →

    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (K : Cells d L R w) (D : Grid d L q),
      K.offset = 0 → ∀ (C : ℝ), (3:ℝ)^d.toNat*C₂ ≤ C →
      ∀ (α : Type), CubeBudget D W (fun _ : α => K) μ η C b c cp c₀ ε
        (fun p => Period.budget p K W μ η C₂ c₀ q) := by
  obtain ⟨C₂,c,b₀,cp,hC,hc,hb,hb',hp,s,hs,h⟩ := Period.torus_prices_with d T
  refine ⟨C₂,c,b₀,cp,hC,hc,hb,hb',hp,s,hs,?_⟩
  intro b hpos hb₀
  obtain ⟨η₀,hη,h₁⟩ := h b hpos hb₀
  refine ⟨η₀,hη,?_⟩
  intro η w he he' hw
  obtain ⟨c₀,S,hc₀,hS,h₂⟩ := h₁ η w he he' hw
  refine ⟨c₀,S,hc₀,hS,?_⟩
  intro n hn
  filter_upwards [h₂ n hn,eventually_gt_atTop (0:ℝ)] with R h₃ hR
  intro μ W hN hs' ha hbal q hq hq' ε hε
  filter_upwards [h₃ μ W hN hs' ha hbal q hq hq' ε hε] with L h₄
  intro _ K D hK C hC' α
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro p a _
    exact (mul_nonneg hc₀.le (p.gammaCube_nonneg W R η C₂ q K.k K.large a)).trans
      ((h₄ p K D).2.1 a)
  · intro p
    have hvol : vol d R (Finset.univ : Region d L) = (torusSites d L:ℝ)/R^d.toNat := by
      rw [vol,Finset.card_univ,card_site]
      rfl
    rw [hvol,sub_le_iff_le_add]
    exact (h₄ p K D).2.2
  · intro _ p a ha
    have hle : C₂ ≤ C / (3:ℝ)^d.toNat := (le_div_iff₀' (by positivity)).mpr hC'
    have hcharge := Period.charge_of_budget p K hK D W η hc₀.le hle hR (h₄ p K D).2.1 ha
    rwa [mul_div_cancel₀ _ (by positivity : (3:ℝ)^d.toNat ≠ 0)] at hcharge
  · intro p
    exact (h₄ p K D).1.1
  · intro p a ha z hz hd
    refine (h₄ p K D).1.2.1 a ha z ?_
    rw [mem_neighborhood_iff D.positive D.divides ha hz,Whitney.torusMaxDist_comm,one_mul]
    exact hd
  · intro p
    exact (h₄ p K D).1.2.2


end WeakExchange.Absorb
