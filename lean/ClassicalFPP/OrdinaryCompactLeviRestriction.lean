import ClassicalFPP.CompactTwistedRestriction
import ClassicalFPP.PointRepresentation
import ClassicalFPP.OrdinaryCompactReciprocity
import ClassicalFPP.OrdinaryInductionAffineAction

/-! Restriction of normalized algebraic induction to an intermediate Levi. -/

noncomputable section

open CategoryTheory
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

open ClassicalFPP.SectionFour ClassicalFPP.RationalComodule

universe u

variable {A B C g h l : Type u}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [CommRing C] [HopfAlgebra ℂ C]
    [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
    [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {Q₀ : GKCoordinates C g} [Q₀.Presentation] {Q : GKCoordinates C h} [Q.Presentation]
    {L : GKCoordinates B l} [L.Presentation]
    (N : NormalizedData P L) (M : NormalizedData Q L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair)
    (ξ : PairCharacter M.parabolicData.parabolicPair) (Z : Representations.{u} L)

local notation "S" => (N.parameterFunctor χ hP).obj Z
local notation "T" => (M.parameterFunctor ξ hQ).obj Z
local notation "W" => pairCharacterTwist χ (N.inflationFunctor.obj Z)
local notation "W₁" => pairCharacterTwist ξ (M.inflationFunctor.obj Z)
local notation "Pp" => N.parabolicData.parabolic
local notation "Qp" => M.parabolicData.parabolic
local notation "rN" => N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap
local notation "rM" => M.parabolicData.compact.coordinate.toCoalgHom.toLinearMap
local notation "ε" => N.parameterEvaluation hP χ Z
local notation "ε₁" => M.parameterEvaluation hQ ξ Z
local notation "κ" => (N.inflationFunctor.obj Z)
local notation "κ₁" => (M.inflationFunctor.obj Z)

omit M hQ ξ in
/-- Evaluation intertwines compact points through the actual ordinary
compact restriction. -/
theorem parameterEvaluation_atPoint (hχ : (χ.value : B) = 1) (k : B →ₐ[ℂ] ℂ)
    (x : (S).V) :
    atPoint k Z.coaction (ε x) =
      ε (atPoint (k.comp N.parabolicData.compact.coordinate.toAlgHom) (S).coaction x) := by
  have h := LinearMap.congr_fun (N.parameterEvaluation_intertwinesRestriction hP χ Z).2 x
  change (W).coact (ε x) = TensorProduct.map ε rN ((S).coact x) at h
  have he := congrArg (fun c : TauCeti.Comodule ℂ B Z.V ↦ c.coact (ε x))
    (N.parameterFibre_coaction_eq χ Z hχ)
  calc
    _ = LinearMap.tensorComponent k.toLinearMap (TensorProduct.map ε rN ((S).coact x)) :=
      congrArg (LinearMap.tensorComponent k.toLinearMap) (he.symm.trans h)
    _ = _ := LinearMap.tensorComponent_map k.toLinearMap ε rN ((S).coact x)

omit M hQ ξ in
/-- Evaluation on a single circle character is injective if the
compact points factor through the inducing compact subgroup and the
circle, in that order. The inducing fibre may contain spectator factors. -/
theorem parameterEvaluation_circleWeight_injective_of_compact_factorization
    (hχ : (χ.value : B) = 1)
    (hA : AlgebraicPointsSeparate A)
    (hspan : (Pp).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (T₁ : ℂˣ →* WithConv (A →ₐ[ℂ] ℂ))
    (hcover : ∀ k : WithConv (A →ₐ[ℂ] ℂ), ∃ (u : B →ₐ[ℂ] ℂ) (z : ℂˣ),
      k = WithConv.toConv (u.comp N.parabolicData.compact.coordinate.toAlgHom) * T₁ z)
    (θ : ℂˣ → ℂ) :
    Set.InjOn (ε) {x : (S).V | ∀ z : ℂˣ, atPoint (T₁ z).ofConv (S).coaction x = θ z • x} := by
  intro x hx y hy hxy
  apply sub_eq_zero.mp
  apply N.parameterEvaluation_separating_compact_translates hP Z hspan (MonoidHom.id _)
    (fun a b hab ↦ hA a b (fun p ↦ hab (WithConv.toConv p))) χ
  intro k
  obtain ⟨u, z, rfl⟩ := hcover k
  change (ε) (atPoint (WithConv.toConv
    (u.comp N.parabolicData.compact.coordinate.toAlgHom) * T₁ z).ofConv (S).coaction (x - y)) = 0
  rw [atPoint_convMul]
  change (ε) (atPoint (u.comp N.parabolicData.compact.coordinate.toAlgHom) (S).coaction
    (atPoint (T₁ z).ofConv (S).coaction (x - y))) = 0
  rw [← N.parameterEvaluation_atPoint hP χ Z hχ, map_sub, hx z, hy z,
    map_sub, map_smul, map_smul, hxy, sub_self, map_zero]

omit M hQ ξ in
/-- The circle characters on the local ordinary induction have the
parity of the order-two element on the inducing fibre. -/
theorem parameterEvaluation_circleWeight_eq_zero_of_parity
    (hχ : (χ.value : B) = 1)
    (T₁ : ℂˣ →* WithConv (A →ₐ[ℂ] ℂ)) (θ : ℂˣ → ℂ)
    (hinj : Set.InjOn (ε)
      {x : (S).V | ∀ z : ℂˣ, atPoint (T₁ z).ofConv (S).coaction x = θ z • x})
    (b : B →ₐ[ℂ] ℂ)
    (hb : (T₁ (-1)).ofConv = b.comp N.parabolicData.compact.coordinate.toAlgHom)
    (σ : ℂ) (hσ : ∀ v, atPoint b Z.coaction v = σ • v)
    (hθ : θ (-1) ≠ σ)
    (x : (S).V) (hx : ∀ z : ℂˣ, atPoint (T₁ z).ofConv (S).coaction x = θ z • x) :
    x = 0 := by
  have he : θ (-1) • (ε) x = σ • (ε) x := by
    have he := (N.parameterEvaluation_atPoint hP χ Z hχ b x).symm
    rw [← hb, hx (-1), map_smul, hσ] at he
    exact he
  have hz : (θ (-1) - σ) • (ε) x = 0 := by
    rw [sub_smul, he, sub_self]
  have hzero : (ε) x = 0 := (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hθ)
  exact hinj hx (by intro z; rw [map_zero, smul_zero]) (by simpa only [map_zero] using hzero)

/-- Restriction to the intermediate Lie algebra and its compact subgroup
has a unique morphism to the local normalized standard module preserving
the inducing evaluation. The root half-density and continuous parameters
enter through the stated equality of inducing differentials. -/
theorem existsUnique_parameterEvaluation_restriction
    (r : GKCoordinates.CompactRestriction P Q₀) (j : h →ₗ⁅ℂ⁆ g)
    (hj : j.comp Q.inclusion = Q₀.inclusion)
    (hja : (j.toLinearMap.rTensor C).comp Q.adjoint.coact =
      Q₀.adjoint.coact.comp j.toLinearMap)
    (a : Qp →ₗ⁅ℂ⁆ Pp)
    (hinc : (Pp).incl.comp a = j.comp (Qp).incl)
    (hproj : N.parabolicData.projection.comp a = M.parabolicData.projection)
    (hcoord : (rM).comp r.coordinate.toCoalgHom.toLinearMap = rN)
    (ψ : PairCharacter Q) (hψ : (ψ.value : C) = 1)
    (hχ : (χ.value : B) = 1) (hξ : (ξ.value : B) = 1)
    (hdiff : ∀ X : Qp, M.halfDensity.differential X + ξ.differential X =
      N.halfDensity.differential (a X) + χ.differential (a X) + ψ.differential X.val) :
    let X₀ := (Representations.restrictLieFunctor j hj hja).obj (Representations.restrictCompact r (S))
    let X := pairCharacterTwist ψ X₀
    ∃! F : X.V →ₗ[ℂ] (T).V, X.Intertwines (T) F ∧ (ε₁).comp F = (ε) := by
  intro X₀ X
  apply M.parameterEvaluation_existsUnique_lift hQ ξ Z X (ε)
  constructor
  · intro Y v
    rw [pairCharacterTwist_action]
    let v₀ : (S).V := v
    change (ε) ((S).action (j Y.val) v₀ + ψ.differential Y.val • v₀) =
      (W₁).action Y ((ε) v₀)
    have hY : j Y.val = (a Y).val := (DFunLike.congr_fun hinc Y).symm
    have hpr : N.parabolicData.projection (a Y) = M.parabolicData.projection Y :=
      DFunLike.congr_fun hproj Y
    rw [map_add, map_smul, hY, N.parameterEvaluation_action, hpr]
    let Z₀ := (Representations.restrictLieFunctor M.parabolicData.projection
      M.parabolicData.projection_inclusion M.parabolicData.projection_adjoint).obj Z
    have hbase (z : Z.V) : (show Z.V from (κ₁).action Y z) =
        Z.action (M.parabolicData.projection Y) z + M.halfDensity.differential Y • z :=
      pairCharacterTwist_action M.halfDensity Z₀ Y z
    have houter (z : Z.V) : (show Z.V from (W₁).action Y z) =
        (show Z.V from (κ₁).action Y z) + ξ.differential Y • z :=
      pairCharacterTwist_action ξ (κ₁) Y z
    have hlocal (z : Z.V) : (show Z.V from (W₁).action Y z) =
        Z.action (M.parabolicData.projection Y) z +
          (M.halfDensity.differential Y + ξ.differential Y) • z := by
      rw [houter, hbase, add_smul, add_assoc]
    have heq := congrArg
      (fun c : ℂ ↦ Z.action (M.parabolicData.projection Y) ((ε) v₀) + c • (ε) v₀) (hdiff Y).symm
    exact Eq.trans (by simpa only [add_smul, add_assoc] using heq) (hlocal ((ε) v₀)).symm

  · have hx := Representations.trivial_twist_restriction_coact r j hj hja ψ hψ (S)
    apply LinearMap.ext
    intro v
    change (W₁).coact ((ε) v) = TensorProduct.map (ε) rM (X.coact v)
    rw [show X.coact = (TensorProduct.map LinearMap.id
        r.coordinate.toCoalgHom.toLinearMap).comp (S).coact from hx]
    let v₀ : (S).V := v
    change (W₁).coact ((ε) v₀) = TensorProduct.map (ε) rM
      (TensorProduct.map (LinearMap.id : (S).V →ₗ[ℂ] (S).V)
        r.coordinate.toCoalgHom.toLinearMap ((S).coact v₀))
    rw [TensorProduct.map_map, LinearMap.comp_id, hcoord]
    have hw := (M.parameterFibre_coaction_eq ξ Z hξ).trans (N.parameterFibre_coaction_eq χ Z hχ).symm
    exact (congrArg (fun c : TauCeti.Comodule ℂ B Z.V ↦ c.coact ((ε) v)) hw).trans
      (LinearMap.congr_fun (N.parameterEvaluation_intertwinesRestriction hP χ Z).2 v)

/-- For the algebraic points of the compact group, a map from a rational
compact type is determined by its evaluation in the actual inducing fibre. -/
theorem parameterEvaluation_pointMap_eq_zero
    (hA : AlgebraicPointsSeparate A)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    {V : Type u} [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ A V)
    (f : (pointRepresentation c).IntertwiningMap (pointRepresentation (S).coaction))
    (hf : ∀ v, N.parameterEvaluation hP χ Z (f v) = 0) : f = 0 := by
  let := c
  let := (S).coaction
  let F := (pointHomEquiv hA c (S).coaction).symm f
  have hF : F.toLinearMap = 0 :=
    N.parameterEvaluation_compactMap_eq_zero hP χ Z hspan F hf
  exact Representation.IntertwiningMap.ext hF

end ClassicalFPP.OrdinaryInduction.NormalizedData
