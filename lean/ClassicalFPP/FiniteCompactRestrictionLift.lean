import ClassicalFPP.RationalCofree
import ClassicalFPP.RationalCompactGKModule
import ClassicalFPP.CompactCoalgebraDecomposition
import ClassicalFPP.InjectiveCorestriction
import ClassicalFPP.CompactHomAveraging
import ClassicalFPP.NoncompactDeterminantHighestWeight
import ClassicalFPP.LeviCartanTriangular
import TauCeti.Algebra.Lie.Sl2.Spectrum
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Finiteness.Basic

noncomputable section

open WithConv TauCeti.Comodule
open ClassicalFPP.CompactHecke
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

universe u v

variable {A B : Type u} {W : Type v} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup W] [Module ℂ W] (c : TauCeti.Comodule ℂ B W)
  (φ : A →ₗc[ℂ] B)

local notation "Cof" A => cofree (B := A) (H := W)
local notation "Res" c => corestrictRationalComodule φ c

private def cofreeRestrictionMap :
    letI := Res (Cof A)
    letI := Cof B
    Hom ℂ B (W ⊗[ℂ] A) (W ⊗[ℂ] B) :=
  letI := Res (Cof A)
  cofreeLift (B := B) (cofreeCounit (B := A))

private theorem cofreeRestrictionMap_toLinearMap :
    letI := Res (Cof A)
    letI := Cof B
    (cofreeRestrictionMap (W := W) φ).toLinearMap = φ.toLinearMap.lTensor W := by
  letI := Res (Cof A)
  letI := Cof B
  apply LinearMap.ext
  intro z
  change (cofreeCounit (B := A) (H := W)).rTensor B
      (φ.toLinearMap.lTensor (W ⊗[ℂ] A) ((Cof A).coact z)) =
    φ.toLinearMap.lTensor W z
  let q := cofreeCounit (B := A) (H := W)
  have he : (q.rTensor B).comp (φ.toLinearMap.lTensor (W ⊗[ℂ] A)) =
      (φ.toLinearMap.lTensor W).comp (q.rTensor A) := by
    apply TensorProduct.ext'
    intro x y
    rfl
  exact (LinearMap.congr_fun he ((Cof A).coact z)).trans
    (congrArg (φ.toLinearMap.lTensor W) (cofreeCounit_coact z))

/-- For a surjective map of coordinate coalgebras, every finite-dimensional
rational module over the quotient embeds in the restriction of a single
finite-dimensional rational module over the original coalgebra, provided
the quotient admits a normalized integral. -/
theorem exists_finite_comodule_embedding_into_corestriction
    [FiniteDimensional ℂ W] (hφ : Function.Surjective φ)
    (hB : AlgebraicPointsSeparate B)
    (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : IsLeftIntegral l) (h₁ : l (1 : B) = 1) :
    letI := c
    letI := Cof A
    ∃ (Y : TauCeti.Subcomodule ℂ A (W ⊗[ℂ] A)), Module.Finite ℂ Y ∧
      letI := Res Y.instComodule
      ∃ i : Hom ℂ B W Y, Function.Injective i := by
  letI := c
  letI := Cof A
  letI := Cof B
  letI := Res (Cof A)
  let i := cofreeLift (B := B) (LinearMap.id : W →ₗ[ℂ] W)
  have hi : Function.Injective i := by
    intro v w h
    have hc (x : W) : cofreeCounit (B := B) (i x) = x :=
      cofreeLift_counit (B := B) (LinearMap.id : W →ₗ[ℂ] W) x
    exact (hc v).symm.trans ((congrArg (cofreeCounit (B := B) (H := W)) h).trans (hc w))
  let p := cofreeRestrictionMap (W := W) φ
  have hp : Function.Surjective p.toLinearMap := by
    rw [cofreeRestrictionMap_toLinearMap]
    exact LinearMap.lTensor_surjective W hφ
  obtain ⟨s, hs⟩ := p.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  let a := s.comp i.toLinearMap
  obtain ⟨Y, hY, ha⟩ := TauCeti.Subcomodule.exists_finite_subcomodule_of_fg
    (R := ℂ) (C := A) (M := W ⊗[ℂ] A) a.range (Submodule.fg_range a)
  letI := Y.instComodule
  letI := Res Y.instComodule
  let f := p.comp (corestrictHom φ Y.subtype)
  have hf (w : W) : ∃ y : Y, f y = i w := by
    refine ⟨⟨a w, ha (LinearMap.mem_range_self a w)⟩, ?_⟩
    exact LinearMap.congr_fun hs (i w)
  obtain ⟨r, hr, hfr⟩ := exists_colinear_generalized_inverse (Res Y.instComodule) (Cof B)
    hB l hl h₁ f.toLinearMap f.map_coact
  let j : Hom ℂ B (W ⊗[ℂ] B) Y := ⟨r, hr⟩
  let e := j.comp i
  have he (v : W) : f (e v) = i v := by
    obtain ⟨y, hy⟩ := hf v
    change f.toLinearMap (r (i v)) = i v
    rw [← hy]
    exact hfr y
  exact ⟨Y, hY, e, fun v w h ↦ hi ((he v).symm.trans ((congrArg f h).trans (he w)))⟩

end ClassicalFPP.RationalComodule

namespace ClassicalFPP.BottomLayerCartan

open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀

set_option maxHeartbeats 1450000 in
/-- Each determinant-shifted Levi highest weight is an actual Cartan weight
of a finite-dimensional rational representation of the ambient compact
group. In particular the shift preserves the rational weight condition
needed for the dominant highest-weight construction. -/
theorem exists_ambientRational_weight_of_determinantShift
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (E : FiniteCoalgebraDecomposition B) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module ℂ W)
      (_ : FiniteDimensional ℂ W) (c : TauCeti.Comodule ℂ A W) (v : W),
      v ≠ 0 ∧ ∀ t : D.h, letI := c
        RationalComodule.lieAction (B := A) W
          (P.compactTangentEquiv (t : P.k)) v =
            (ξ + C.noncompactShift) t • v := by
  letI := E.decidable
  let τ' := characterTwistLeviType (Q.noncompactDeterminantCharacter C.ambientPoints C.leviPoints) τ
  letI := τ'.action
  letI : TauCeti.Comodule ℂ A ((Fin τ'.dim → ℂ) ⊗[ℂ] A) :=
    cofree (B := A) (H := Fin τ'.dim → ℂ)
  let l := CompactHecke.localUnit E.summand E.internal (Singleton.singleton E.trivial)
  obtain ⟨Y, hY, i, hi⟩ := exists_finite_comodule_embedding_into_corestriction τ'.action
    Q.restriction.toCoalgHom Q.restriction_surjective C.leviPoints l
    (CompactHecke.integralAtTrivial_left E.summand E.internal E.trivial E.trivial_eq)
    (CompactHecke.integralAtTrivial_one E.summand E.internal E.trivial E.trivial_eq)
  obtain ⟨w, hw, hwt, _⟩ := (Q.noncompactDeterminantTwist_highestWeight_iff C τ ξ).mpr hτ
  let V := ↥Y
  let cA : TauCeti.Comodule ℂ A V := Y.instComodule
  let cB : TauCeti.Comodule ℂ B V :=
    corestrictRationalComodule (C := A) (D := B) (U := V) Q.restriction.toCoalgHom cA
  letI := cA
  let v : V := i w
  have hv : v ≠ 0 := fun hz ↦ hw (hi (hz.trans i.map_zero.symm))
  have hweight (t : D.h) :
      RationalComodule.lieAction (B := A) V (P.compactTangentEquiv (t : P.k)) v =
        (ξ + C.noncompactShift) t • v := by
    have ht : P.compactTangentEquiv (t : P.k) = Q.compactInclusion (C.tangent t) := by
      apply P.injective_inclusion
      exact (P.compactTangentEquiv_inclusion (t : P.k)).trans
        ((C.tangent_eq t).symm.trans
          ((DFunLike.congr_fun Q.levi_inclusion (C.tangent t)).trans
            (DFunLike.congr_fun Q.ambient_inclusion (C.tangent t))))
    let ψ := tangentFunctional B (C.tangent t)
    have he : ψ.comp Q.restriction.toCoalgHom.toLinearMap =
        tangentFunctional A (Q.compactInclusion (C.tangent t)) :=
      (Q.compact_differential (C.tangent t)).symm
    let evalA (ℓ : A →ₗ[ℂ] ℂ) : V := LinearMap.tensorComponent ℓ (cA.coact v)
    let evalB : V := LinearMap.tensorComponent ψ (cB.coact v)
    have hEval : evalB = evalA (ψ.comp Q.restriction.toCoalgHom.toLinearMap) := by
      change LinearMap.tensorComponent ψ
        (TensorProduct.map LinearMap.id Q.restriction.toCoalgHom.toLinearMap (cA.coact v)) =
        LinearMap.tensorComponent (ψ.comp Q.restriction.toCoalgHom.toLinearMap) (cA.coact v)
      rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
    have ha : evalB = evalA (tangentFunctional A (Q.compactInclusion (C.tangent t))) :=
      hEval.trans (congrArg evalA he)
    have hLevi := (@lieAction_apply B _ _ (Fin τ'.dim → ℂ) _ _ τ'.action
      (C.tangent t) w).symm.trans (hwt t)
    have hNatural := @differential_natural B _ _ (Fin τ'.dim → ℂ) V
      _ _ _ _ τ'.action cB (C.tangent t) i w
    have hBweight : evalB = (ξ + C.noncompactShift) t • v :=
      hNatural.trans ((congrArg (fun z : Fin τ'.dim → ℂ ↦ i z) hLevi).trans
        (i.toLinearMap.map_smul _ _))
    calc
      _ = evalA (tangentFunctional A (Q.compactInclusion (C.tangent t))) :=
        congrArg (fun y ↦ RationalComodule.lieAction (B := A) V y v) ht
      _ = evalB := ha.symm
      _ = _ := hBweight
  exact ⟨V, inferInstanceAs (AddCommGroup ↥Y), inferInstanceAs (Module ℂ ↥Y),
    hY, cA, v, hv, hweight⟩

/-- The determinant shift is integral on every ambient compact coroot. -/
theorem determinantShift_integral_compactCoroot
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (E : FiniteCoalgebraDecomposition B) (α : D.h.root) :
    ∃ k : ℤ, (ξ + C.noncompactShift) (D.coroot α) = (k : ℂ) := by
  obtain ⟨W, iW, mW, fW, c, v, hv, hw⟩ :=
    C.exists_ambientRational_weight_of_determinantShift τ ξ hτ E
  letI := iW
  letI := mW
  letI := fW
  letI := c
  let ρ := (RationalComodule.lieAction (B := A) W).comp P.compactTangentEquiv.toLieHom
  letI := LieRingModule.compLieHom W ρ
  letI := LieModule.compLieHom W ρ
  obtain ⟨x, y, hxy⟩ := D.coroot_bracket α
  have hcoroot : (D.coroot α : P.k) ≠ 0 := by
    intro hz
    have hz' : D.coroot α = 0 := Subtype.ext hz
    have he := D.coroot_normalized α
    rw [hz'] at he
    rw [← LieModule.Weight.toLinear_apply, map_zero] at he
    norm_num at he
  have ht : IsSl2Triple (D.coroot α : P.k) (x : P.k) (y : P.k) := by
    refine ⟨hcoroot, hxy, ?_, ?_⟩
    · have he := C.compactRootSpace_lie_eq_smul α.1.toLinear x.property (D.coroot α)
      rw [LieModule.Weight.toLinear_apply, D.coroot_normalized] at he
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) from by norm_num, Nat.cast_smul_eq_nsmul] at he
      exact he
    · have he := C.compactRootSpace_lie_eq_smul (-α.1.toLinear) y.property (D.coroot α)
      rw [LinearMap.neg_apply, LieModule.Weight.toLinear_apply, D.coroot_normalized, neg_smul] at he
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) from by norm_num, Nat.cast_smul_eq_nsmul] at he
      exact he
  have he : (LieModule.toEnd ℂ P.k W (D.coroot α : P.k)).HasEigenvalue
      ((ξ + C.noncompactShift) (D.coroot α)) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr (hw _), hv⟩
  exact TauCeti.exists_int_of_hasEigenvalue (M := W) ht he

/-- A dominant determinant-shifted Levi weight evaluates to nonnegative
integers on the original positive compact coroots. -/
theorem determinantShift_dominant_integral_coroots
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hdom : C.compactDominant (ξ + C.noncompactShift)) (E : FiniteCoalgebraDecomposition B)
    (α : D.h.root) (hα : 0 < (α.1 D.positiveElement).re) :
    ∃ m : ℕ, (ξ + C.noncompactShift) (D.coroot α) = (m : ℂ) := by
  obtain ⟨k, hk⟩ := C.determinantShift_integral_compactCoroot τ ξ hτ E α
  have hpos : 0 ≤ k := by
    have h := hdom.2 α hα
    rw [hk, Complex.intCast_re] at h
    exact_mod_cast h
  refine ⟨k.toNat, ?_⟩
  rw [hk, ← Int.cast_natCast, Int.toNat_of_nonneg hpos]

end ClassicalFPP.BottomLayerCartan
