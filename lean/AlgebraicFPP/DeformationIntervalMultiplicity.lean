import SharedGK.Modules.Basic
import AlgebraicFPP.DeformationRank
import AlgebraicFPP.DeformationComplement
import AlgebraicFPP.DeformationOrderChange

noncomputable section

set_option quotPrecheck false

open CategoryTheory Representation TauCeti.Comodule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionThree

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.HarishChandra
set_option maxHeartbeats 760000
set_option maxRecDepth 2900

open ABPTV
open scoped Classical
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "zeroRay" => (⟨0,le_refl (0 : ℝ)⟩ : Ray)
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g₀] [LieAlgebra ℝ g₀]
    {P : GKCoordinates (ℂ ⊗[ℝ] A₀) (ℂ ⊗[ℝ] g₀)} [R : P.Presentation]
    {γ : PairConjugation P} (K : CompactRealization A₀)
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "g" => ℂ ⊗[ℝ] g₀
local notation:max "krep" c:max => ((pointRepresentation c).comp K.complexPoints)

/-- Equation (5) and constancy along the ray of Theorem 3.12.
Even at a collision of exponents, the rank of the ordered standard
operator on the detecting multiplicity space is the rank of the
internal factor at the original parameter. -/
theorem interval_multiplicity
    (hreal : γ.coordinate = CoordinateConjugation.complexification A₀)
    (hconj : ∀ Y : g₀, γ.lie ((1 : ℂ) ⊗ₜ[ℝ] Y) = (1 : ℂ) ⊗ₜ[ℝ] Y)
    (S₀ : ClassicalFPP.Representations.{0} P) (S : Ray → ClassicalFPP.Representations.{0} P)
    (J : Ray → HC.{0} R.pair) (F : ∀ t, S₀.V ≃ₗ[ℂ] (S t).V)
    (hF : ∀ t, (S t).coact.comp (F t).toLinearMap =
      ((F t).toLinearMap.rTensor A).comp S₀.coact)
    (hJ : ∀ t, Simple (J t)) (hsub : ∀ t, GK.IsSubquotient (J t).obj (S t))
    (μ τ : CompactType A₀)
    (hμ : ∀ t, μ.Occurs (inCoordinates R (J t)).coaction)
    (hm : Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep S₀.coaction)) = 1)
    (H : ∀ t, (inCoordinates (P := P) R (J t)).InvariantHermitianForm γ)
    (hpos : ∀ t (u : (J t).obj.V), u ∈ μ.isotypic (inCoordinates R (J t)).coaction →
      u ≠ 0 → 0 < ((H t).toForm u u).re)
    (S₁ S₂ : Ray → ClassicalFPP.Representations.{0} P)
    (J' : Ray → HC.{0} R.pair) (op : ∀ t, S₁ t ⟶ S₂ t)
    (hJ' : ∀ t, Simple (J' t)) (hsub' : ∀ t, GK.IsSubquotient (J' t).obj (S₁ t))
    (hμ' : ∀ t, μ.Occurs (inCoordinates R (J' t)).coaction)
    (hm' : ∀ t, letI := μ.action
                letI := (S₁ t).coaction
                Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A (Fin μ.dim → ℂ) (S₁ t).V) = 1)
    (hirr : ∀ t, Simple (Representations.intertwinerImage (op t)))
    (hn : ∀ t, letI := μ.action
               letI := (S₁ t).coaction
               ∃ (i : TauCeti.Comodule.Hom ℂ A (Fin μ.dim → ℂ) (S₁ t).V) (u : Fin μ.dim → ℂ),
                 Representations.linearMap (op t) (i u) ≠ 0)
    (changeOrder : ∀ t, NormalizedOrderChange K μ (S t) (S₁ t) (J t) (J' t) (H t))
    {Ω N D D' M W : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]
    [AddCommGroup D] [Module ℂ D] [AddCommGroup D'] [Module ℂ D']
    [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
    (ω : Representation ℂ K.K W)
    (R₁ : ∀ t, IntertwiningMap (krep τ.action) (krep (S₁ t).coaction) ≃ₗ[ℂ] M)
    (R₂ : ∀ t, IntertwiningMap (krep τ.action) (krep (S₂ t).coaction) ≃ₗ[ℂ]
      IntertwiningMap (krep τ.action) ω)
    (ν : MeasureTheory.Measure Ω) (derived : D' →ₗ[ℂ] D) (parameter ζ direction : D →ₗ[ℂ] ℂ)
    (hcentral : direction.comp derived = 0) (split : Ω → D) (hsplit : ∀ n, split n ∈ derived.range)
    (kernel : ℝ → M → Ω → N) (B : ℂ → ℂ → M →ₗ[ℂ] N)
    (hBI : ∀ (v : ℂ) (s : ℝ), 0 < s → ∀ u,
      B v s u = ∫ n, Complex.exp ((parameter + (s : ℂ) • ζ + v • direction) (split n)) •
        kernel s u n ∂ν)
    (hBm : ∀ v u, MeromorphicOn (fun s ↦ B v s u) Set.univ)
    (regular : ℂ)
    (hr : ∀ (t : Ray) u, ContinuousAt (fun s ↦ B (t.val : ℂ) s u) regular)
    (C : Ray → N →ₗ[ℂ] IntertwiningMap (krep τ.action) ω)
    (hfactor : ∀ t, (R₂ t).toLinearMap.comp
        (Representations.compactMultiplicityMap K.complexPoints (krep τ.action) (op t)) =
        (C t).comp ((B (t.val : ℂ) regular).comp (R₁ t).toLinearMap))
    (hD5 : ∀ t, LocalBranchingFactorization (krep τ.action) ω (C t))
    (t : Ray) :
    let Aₜ := Representations.compactMultiplicityMap K.complexPoints (krep τ.action) (op t)
    Module.finrank ℂ (IntertwiningMap (R.action τ.action) (J t).obj.compactAction) =
      Module.finrank ℂ Aₜ.range ∧
    Module.finrank ℂ Aₜ.range = Module.finrank ℂ ((C t).comp (B 0 regular)).range ∧
    Module.finrank ℂ ((C t).comp (B 0 regular)).range = Module.finrank ℂ (B 0 regular).range := by
  have hsort (t : Ray) := detecting_dimension_of_change K hreal hconj μ τ S₀ (S t) (S₁ t)
    (F t) (hF t) (J t) (J' t) (H t) (hJ t) (hJ' t) (hsub t) (hsub' t)
    (selected_nondegenerate (J t) (hJ t) μ (hμ t) (H t) (hpos t)).1 hm (hm' t) (changeOrder t)
  have hzero (u : M) : ContinuousAt (fun s ↦ B 0 s u) regular := by
    simpa only [Complex.ofReal_zero] using hr zeroRay u
  have hfixed (t : Ray) : B (t.val : ℂ) regular = B 0 regular :=
    meromorphic_central_twist_operator_constant ν derived parameter ζ direction
      hcentral split hsplit kernel B hBI hBm _ regular (hr t) hzero
  let e := fun t ↦ Classical.choice (selected_operator_multiplicity K J μ τ
    S₁ S₂ J' op hJ' hsub' hμ' hm' hirr hn hsort t)
  exact rank_of_sorted_operator K (J t) τ _ (B 0 regular) (C t)
    (R₁ t) (R₂ t) (e t) (by rw [hfactor, hfixed]) ((hD5 t).injOn _)

end ClassicalFPP.SectionThree
