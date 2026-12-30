import SharedGK.Modules.Basic
import AlgebraicFPP.DeformationSelectedOrder
import AlgebraicFPP.DeformationAtEquality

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

set_option maxHeartbeats 1250000 in
/-- The sign for the ordered standard image, allowing singularities of the
internal family before multiplication by its complementary operator. -/
theorem negative_index_of_meromorphic_order
    (hreal : γ.coordinate = CoordinateConjugation.complexification A₀)
    (hconj : ∀ Y : g₀, γ.lie ((1 : ℂ) ⊗ₜ[ℝ] Y) = (1 : ℂ) ⊗ₜ[ℝ] Y)
    (S₀ : ClassicalFPP.Representations.{0} P) (S : ℂ → ClassicalFPP.Representations.{0} P)
    (J : Ray → HC.{0} R.pair)
    (hJ : ∀ t, Simple (J t)) (hsub : ∀ t, GK.IsSubquotient (J t).obj (S (t.val : ℂ)))
    (μ τ : CompactType A₀)
    (hμ : ∀ t, μ.Occurs (inCoordinates R (J t)).coaction)
    (hm : Module.finrank ℂ (IntertwiningMap (krep μ.action) (krep S₀.coaction)) = 1)
    (H : ∀ t, (inCoordinates (P := P) R (J t)).InvariantHermitianForm γ)
    (hpos : ∀ t (u : (J t).obj.V), u ∈ μ.isotypic (inCoordinates R (J t)).coaction →
      u ≠ 0 → 0 < ((H t).toForm u u).re)
    {E : Type} [AddCommGroup E] [Module ℂ E] (ev : S₀.V →ₗ[ℂ] E)
    (hsep : ∀ v, (∀ k, ev ((krep S₀.coaction) k v) = 0) → v = 0)
    (z : Module.Dual ℂ g) (hz : ∀ X, z (γ.lie X) = star (z X))
    (ε : ∀ t, (S t).V →ₗ[ℂ] E)
    (hfamily : SectionFour.HasAffineAlgebraicAction S₀ S ev ε z)
    (j : IntertwiningMap (krep μ.action) (krep S₀.coaction))
    (hD4 : ∃ x : isotypic (krep τ.action) (Representation.tprod (krep P.adjoint) (krep μ.action)),
      TensorProduct.lift (z.smulRight (ev.comp j.toLinearMap)) x.val ≠ 0)
    (S₁ S₂ : Ray → ClassicalFPP.Representations.{0} P)
    (op : ∀ t, S₁ t ⟶ S₂ t)
    (hirr : ∀ t, Simple (Representations.intertwinerImage (op t)))
    (hn : ∀ t, letI := μ.action
               letI := (S₁ t).coaction
               ∃ (i : TauCeti.Comodule.Hom ℂ A (Fin μ.dim → ℂ) (S₁ t).V) (u : Fin μ.dim → ℂ),
                 Representations.linearMap (op t) (i u) ≠ 0)
    (changeOrder : ∀ t, GenericOrder (S (t.val : ℂ)) (S₁ t))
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
    (C : Ray → N →ₗ[ℂ] IntertwiningMap (krep τ.action) ω)
    (hfactor : ∀ t, RegularMultiplicityProduct regular
      (((R₂ t).toLinearMap.comp
        (Representations.compactMultiplicityMap K.complexPoints (krep τ.action) (op t))).comp
          (R₁ t).symm.toLinearMap) (B (t.val : ℂ)) (C t))
    (hD5 : ∀ t, LocalBranchingFactorization (krep τ.action) ω (C t)) :
    SectionNine.NegativeIndexAtLeast (H zeroRay).toForm (J zeroRay).obj.compactAction (R.action τ.action) 1 := by
  obtain ⟨F,Δ,hF,_,ha,_,he⟩ := hfamily
  have hord (t : Ray) := GenericOrder.selected K μ (changeOrder t) (J t) (hJ t)
    (hsub t) (hμ t) ((moving_compact_multiplicity K S₀ (S (t.val : ℂ)) μ
      (F (t.val : ℂ)) (hF (t.val : ℂ))).trans hm)
  obtain ⟨Q,hQ⟩ := common_factor_of_central_deformation R₁
    (fun t ↦ (R₂ t).toLinearMap.comp
      (Representations.compactMultiplicityMap K.complexPoints (krep τ.action) (op t)))
    ν derived parameter ζ direction hcentral split hsplit kernel B hBI hBm regular C hfactor
    (hD5 zeroRay).injective
  let e := fun t ↦ Classical.choice (selected_operator_multiplicity K J μ τ
    S₁ S₂ J op hJ (fun t ↦ (hord t).1) hμ (fun t ↦ (hord t).2) hirr hn (fun _ ↦ rfl) t)
  exact negative_index_of_sorted_ray K hreal hconj S₀ (fun t ↦ S (t.val : ℂ)) J
    (fun t ↦ F (t.val : ℂ)) (fun t ↦ hF (t.val : ℂ)) Δ (fun t ↦ ha (t.val : ℂ))
    hJ hsub μ τ hμ hm H hpos ev hsep z hz he j hD4
    (fun t ↦ Representations.compactMultiplicityMap K.complexPoints (krep τ.action) (op t))
    Q C R₁ R₂ e hQ (fun t ↦ (hD5 t).injOn _)

end ClassicalFPP.SectionThree
