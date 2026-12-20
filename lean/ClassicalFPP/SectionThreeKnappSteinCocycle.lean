import ClassicalFPP.SectionThreeLocalFactors
import ClassicalFPP.MeromorphicOpenAgreement
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Application of the normalized Knapp–Stein cocycle to a finite sequence of parabolics. -/

noncomputable section

open Representation Filter
open scoped Topology

namespace ClassicalFPP.SectionThree

universe u

/-- Assume the identity and composition laws for the normalized standard
intertwining operators on the indicated compact representations. Then
the operator between the endpoints is the ordered product of the
successive operators. The external input is Knapp–Stein, *Intertwining
Operators for Semisimple Groups, II* (1980), Theorem 8.4 and the identity
normalization. The hypotheses are imposed wherever the indicated
operators are defined. -/
theorem standardIntertwinerProduct_eq_of_cocycle {K : Type*} [Group K] (n : ℕ) :
    ∀ {V : Fin (n + 1) → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      (π : ∀ i, Representation ℂ K (V i))
      (A : ∀ i j, (π i).IntertwiningMap (π j)),
      (∀ i, A i i = IntertwiningMap.id (π i)) →
      (∀ i j k, A i k = (A j k).comp (A i j)) →
      standardIntertwinerProduct n π (fun j ↦ A j.castSucc j.succ) = A 0 (Fin.last n) := by
  induction n with
  | zero =>
    intro V _ _ π A hId _
    exact (hId 0).symm
  | succ n ih =>
    intro V _ _ π A hId hComp
    have h := ih (fun i ↦ π i.castSucc) (fun i j ↦ A i.castSucc j.castSucc)
      (fun i ↦ hId i.castSucc) (fun i j k ↦ hComp i.castSucc j.castSucc k.castSucc)
    change (A (Fin.last n).castSucc (Fin.last (n + 1))).comp
      (standardIntertwinerProduct n (fun i ↦ π i.castSucc)
        (fun j ↦ A j.castSucc.castSucc j.succ.castSucc)) = _
    rw [h]
    exact (hComp 0 (Fin.last n).castSucc (Fin.last (n + 1))).symm

/-- A sequence of parabolics with identified endpoint compact
representations gives the factorization required in Theorem 3.12,
using the Knapp–Stein cocycle as a hypothesis. -/
def standardIntertwinerFactorization_of_cocycle {K U W : Type*} [Group K]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {η : Representation ℂ K U} {ω : Representation ℂ K W}
    (C : η.IntertwiningMap ω) (n : ℕ)
    {V : Fin (n + 1) → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (π : ∀ i, Representation ℂ K (V i))
    (A : ∀ i j, (π i).IntertwiningMap (π j))
    (hId : ∀ i, A i i = IntertwiningMap.id (π i))
    (hComp : ∀ i j k, A i k = (A j k).comp (A i j))
    (e : η.Equiv (π 0)) (f : (π (Fin.last n)).Equiv ω)
    (hC : C = f.toIntertwiningMap.comp ((A 0 (Fin.last n)).comp e.toIntertwiningMap)) :
    StandardIntertwinerFactorization C where
  length := n
  spaces := V
  action := π
  start := e
  finish := f
  factor j := A j.castSucc j.succ
  comp_eq := by rwa [standardIntertwinerProduct_eq_of_cocycle n π A hId hComp]

/-- At a parameter where the two normalized operators are regular,
the inverse identity of Knapp–Stein, Lemma 8.3(i), identifies their
compact multiplicity spaces. -/
theorem standardIntertwiner_multiplicity_bijective_of_inverse
    {K F U W : Type*} [Group K] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ K F) (ρ : Representation ℂ K U) (σ : Representation ℂ K W)
    (A : ρ.IntertwiningMap σ) (B : σ.IntertwiningMap ρ)
    (hBA : B.comp A = IntertwiningMap.id ρ) (hAB : A.comp B = IntertwiningMap.id σ) :
    Function.Bijective (IntertwiningMap.llcomp τ ρ σ A) := by
  let a := IntertwiningMap.llcomp τ ρ σ A
  let b := IntertwiningMap.llcomp τ σ ρ B
  have hl : Function.LeftInverse b a := by
    intro f
    ext x
    exact congrArg (fun T : ρ.IntertwiningMap ρ ↦ T (f x)) hBA
  have hr : Function.RightInverse b a := by
    intro f
    ext x
    exact congrArg (fun T : σ.IntertwiningMap σ ↦ T (f x)) hAB
  exact ⟨hl.injective, hr.surjective⟩

/-- The same composition law on a fixed compact multiplicity space
identifies the endpoint map using only the regular values on that space. -/
theorem multiplicityFactorProduct_eq_of_cocycle (n : ℕ) :
    ∀ {V : Fin (n + 1) → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      (A : ∀ i j, V i →ₗ[ℂ] V j),
      (∀ i, A i i = LinearMap.id) →
      (∀ i j k, A i k = (A j k).comp (A i j)) →
      multiplicityFactorProduct n (fun j ↦ A j.castSucc j.succ) = A 0 (Fin.last n) := by
  induction n with
  | zero =>
    intro V _ _ A hId _
    exact (hId 0).symm
  | succ n ih =>
    intro V _ _ A hId hComp
    have h := ih (V := fun i ↦ V i.castSucc) (fun i j ↦ A i.castSucc j.castSucc)
      (fun i ↦ hId i.castSucc) (fun i j k ↦ hComp i.castSucc j.castSucc k.castSucc)
    change (A (Fin.last n).castSucc (Fin.last (n + 1))).comp
      (multiplicityFactorProduct n (V := fun i ↦ V i.castSucc)
        (fun j ↦ A j.castSucc.castSucc j.succ.castSucc)) = _
    rw [h]
    exact (hComp 0 (Fin.last n).castSucc (Fin.last (n + 1))).symm

/-- The endpoint formula uses only the forward maps of a gallery, so
the intermediate and long operators can have kernels at the parameter. -/
theorem multiplicityFactorProduct_eq_of_forward_cocycle (n : ℕ) :
    ∀ {V : Fin (n + 1) → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      (A : ∀ i j : Fin (n + 1), i ≤ j → V i →ₗ[ℂ] V j),
      (∀ i, A i i le_rfl = LinearMap.id) →
      (∀ i j k (hij : i ≤ j) (hjk : j ≤ k), A i k (hij.trans hjk) = (A j k hjk).comp (A i j hij)) →
      multiplicityFactorProduct n (fun j ↦ A j.castSucc j.succ (Nat.le_succ j.val)) =
        A 0 (Fin.last n) (Fin.zero_le _) := by
  induction n with
  | zero =>
    intro V _ _ A hId _
    exact (hId 0).symm
  | succ n ih =>
    intro V _ _ A hId hComp
    have h := ih (V := fun i ↦ V i.castSucc)
      (fun i j hij ↦ A i.castSucc j.castSucc hij)
      (fun i ↦ hId i.castSucc)
      (fun i j k hij hjk ↦ hComp i.castSucc j.castSucc k.castSucc hij hjk)
    change (A (Fin.last n).castSucc (Fin.last (n + 1)) (Nat.le_succ n)).comp
      (multiplicityFactorProduct n (V := fun i ↦ V i.castSucc)
        (fun j ↦ A j.castSucc.castSucc j.succ.castSucc (Nat.le_succ j.val))) = _
    rw [h]
    exact (hComp 0 (Fin.last n).castSucc (Fin.last (n + 1)) (Fin.zero_le _) (Nat.le_succ n)).symm

/-- In a forward gallery of regular values, injectivity of the local
factors on the detecting multiplicity implies injectivity of the
complementary factor there. -/
theorem multiplicityFactor_injective_of_forward_cocycle (n : ℕ)
    {V : Fin (n + 1) → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (A : ∀ i j : Fin (n + 1), i ≤ j → V i →ₗ[ℂ] V j)
    (hId : ∀ i, A i i le_rfl = LinearMap.id)
    (hComp : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k), A i k (hij.trans hjk) = (A j k hjk).comp (A i j hij))
    (hAdjacent : ∀ j : Fin n, Function.Injective (A j.castSucc j.succ (Nat.le_succ j.val))) :
    Function.Injective (A 0 (Fin.last n) (Fin.zero_le _)) := by
  rw [← multiplicityFactorProduct_eq_of_forward_cocycle n A hId hComp]
  exact multiplicityFactorProduct_injective n _ hAdjacent

/-- When the successive regular operators are injective on a fixed
compact multiplicity space, the complementary endpoint operator is
injective on that space. -/
theorem multiplicityFactor_injective_of_cocycle (n : ℕ)
    {V : Fin (n + 1) → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (A : ∀ i j, V i →ₗ[ℂ] V j)
    (hId : ∀ i, A i i = LinearMap.id)
    (hComp : ∀ i j k, A i k = (A j k).comp (A i j))
    (hAdjacent : ∀ j : Fin n, Function.Injective (A j.castSucc j.succ)) :
    Function.Injective (A 0 (Fin.last n)) := by
  rw [← multiplicityFactorProduct_eq_of_cocycle n A hId hComp]
  exact multiplicityFactorProduct_injective n _ hAdjacent

/-- Specialize a composition identity of normalized intertwiners on a
compact multiplicity space at a regular parameter. The identity may be
known only on a punctured neighborhood, and none of the three values
at the parameter needs to be invertible. -/
theorem knappStein_comp_at_regular_parameter
    {X E F W : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (z : X) {l : Filter X} [NeBot l] (hl : l ≤ 𝓝 z)
    (A : X → E →L[ℂ] W) (B : X → E →L[ℂ] F) (C : X → F →L[ℂ] W)
    (ha : ContinuousAt A z) (hb : ContinuousAt B z) (hc : ContinuousAt C z)
    (hcomp : A =ᶠ[l] (fun x ↦ (C x).comp (B x))) :
    A z = (C z).comp (B z) :=
  tendsto_nhds_unique_of_eventuallyEq (ha.tendsto.mono_left hl)
    ((hc.clm_comp hb).tendsto.mono_left hl) hcomp

/-- Regularity of a sorting family and its inverse specializes the
generic inverse identities, including at equal exponents. -/
theorem knappStein_sorting_inverse_at_regular_parameter
    {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (z : X) {l : Filter X} [NeBot l] (hl : l ≤ 𝓝 z)
    (R : X → E →L[ℂ] F) (S : X → F →L[ℂ] E)
    (hR : ContinuousAt R z) (hS : ContinuousAt S z)
    (hSR : ∀ᶠ x in l, (S x).comp (R x) = ContinuousLinearMap.id ℂ E)
    (hRS : ∀ᶠ x in l, (R x).comp (S x) = ContinuousLinearMap.id ℂ F) :
    (S z).comp (R z) = ContinuousLinearMap.id ℂ E ∧
      (R z).comp (S z) = ContinuousLinearMap.id ℂ F :=
  ⟨(knappStein_comp_at_regular_parameter z hl (fun _ ↦ ContinuousLinearMap.id ℂ E)
    R S continuousAt_const hR hS (hSR.mono fun _ h ↦ h.symm)).symm,
   (knappStein_comp_at_regular_parameter z hl (fun _ ↦ ContinuousLinearMap.id ℂ F)
    S R continuousAt_const hS hR (hRS.mono fun _ h ↦ h.symm)).symm⟩

/-- A normalized local family that is the identity on an open set of
parameters has a regular identity value on the whole parameter line.
This applies to the degree-two plane--line multiplicity in both directions
of the exchange. -/
theorem knappStein_identity_on_multiplicity_of_open_agreement
    {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    (B : ℂ → M →ₗ[ℂ] M)
    (hB : ∀ v, MeromorphicNFOn (fun z ↦ B z v) Set.univ)
    {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty)
    (hnorm : ∀ z ∈ U, B z = LinearMap.id) :
    ∀ z, (∀ v, AnalyticAt ℂ (fun w ↦ B w v) z) ∧ B z = LinearMap.id := by
  intro z
  have he (v : M) : (fun w ↦ B w v) =ᶠ[𝓝 z] (fun _ ↦ v) := by
    have hg : AnalyticAt ℂ (fun _ : ℂ ↦ v) z := analyticAt_const
    apply ((hB v (Set.mem_univ z)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hg.meromorphicNFAt).mp
    apply meromorphic_eventuallyEq_of_open_agreement (hB v).meromorphicOn (MeromorphicOn.const v) hU hne
    intro w hw
    rw [hnorm w hw, LinearMap.id_apply]
  exact ⟨fun v ↦ analyticAt_const.congr (he v).symm,
    LinearMap.ext fun v ↦ (he v).eq_of_nhds⟩

end ClassicalFPP.SectionThree
