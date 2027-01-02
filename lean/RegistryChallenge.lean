-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Dense
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

/-- Theorem 1.1. Exact affinity at each sufficiently large fixed repulsion. -/
def theorem_1_1 : Prop := ∀ d : Dim, ExactLaw d

/-- Corollary 1.2. Existence, maximality and the limits of the two densities. -/
def corollary_1_2 : Prop := ∀ d : Dim, EndsLaw d

/-- Theorem 1.3. Intermediate charge is rare on arbitrarily large scales. -/
def theorem_1_3 : Prop := ∀ d : Dim, SpatialLaw d

/-- Theorem 1.4. Stability for finite-range interactions of strength at most ε/U. -/
def theorem_1_4 : Prop := ∀ d : Dim, StabilityLaw d

/-- Lemma 2.1. Rotation for the unperturbed model and fixed perturbations. -/
def lemma_2_1 : Prop := ∀ d : Dim, EffectiveLaw d

/-- Lemma 3.1. A bound on lowering the energy by a doublon potential. -/
def lemma_3_1 : Prop := ∀ d : Dim, FewLaw d

/-- Lemma 4.1. Contour costs, read children and collar volumes. -/
def lemma_4_1 : Prop := ∀ d : Dim, ContourLaw d

/-- Lemma 5.1. Localization on the decision tree. -/
def lemma_5_1 : Prop := ∀ d : Dim, TreeLaw d

/-- Lemma 5.2. Price of a full or low node. -/
def lemma_5_2 : Prop := ∀ d : Dim, PriceLaw d

/-- Proposition 5.3. The costs along a chain, with a common tilt per leaf. -/
def proposition_5_3 : Prop := ∀ d : Dim, ChainLaw d

/-- Proposition 6.1. Joining along a translated grid region. -/
def proposition_6_1 : Prop := ∀ d : Dim, LowLaw d

/-- Corollary 6.2. Comparison with the line at the higher density. -/
def corollary_6_2 : Prop := ∀ d : Dim, LowLineLaw d

/-- Proposition 7.1. Joining in the dense region for both dimensions. -/
def proposition_7_1 : Prop := DenseLaw

/-- Proposition 8.1. Leaf energy for states supported on the leaf. -/
def proposition_8_1 : Prop := ∀ d : Dim, ExactHubbard.LeafLaw d

/-- Proposition 9.1. Expected low volume and contour cost. -/
def proposition_9_1 : Prop := ∀ d : Dim, AllLaw d

/-- Proposition 9.2. Affinity of the effective energy. -/
def proposition_9_2 : Prop := ∀ d : Dim, EffectiveAffinity d

end ExactHubbard
