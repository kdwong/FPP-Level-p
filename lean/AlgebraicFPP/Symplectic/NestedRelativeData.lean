import AlgebraicFPP.Symplectic.NestedCompactRestriction

/-! Relative cohomological induction for nested theta-stable parabolics
with a common positive Cartan and a connected inner compact Levi. -/

noncomputable section

set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

open LieAlgebra LieModule Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B S g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing S] [HopfAlgebra ℂ S]
  {P : CartanPair A₀ g₀} (R : ProperThetaStableParabolic P S)
  (Q : ProperThetaStableParabolic P B)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀

variable [P.pairCoordinates.Presentation] [R.ambientPair.Presentation] [Q.ambientPair.Presentation]

def relativeOfNestedRestrictions
    (hcart : R.C = Q.C) (hpar : R.q ≤ Q.q) (hlevi : R.l ≤ Q.l)
    (hp : AlgebraicPointsSeparate S)
    (hc : ∀ e : S, e * e = e → e = 0 ∨ e = 1)
    (r : B →ₐc[ℂ] S) (hr : r.comp Q.restriction = (R).restriction) :
    SectionFour.NestedNormalizedParabolicData R Q := by
  letI : Module.Free ℂ S := Module.Free.of_divisionRing ℂ S
  letI : Module.Flat ℂ S := Module.Flat.of_free
  let O : GKCoordinates S Q.l := SectionFour.coordinateRestrictedPair Q.leviPair r
  let K := (R).q.comap Q.l.incl
  let j : K →ₗ⁅ℂ⁆ (R).q :=
    { toFun := fun x ↦ ⟨(x : Q.l).val, x.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := rfl }
  have ht := R.restriction_inclusion_injective
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ S) :=
    Module.Finite.of_injective (P.inclusion.comp (R).compactInclusion).toLinearMap
      (P.injective_inclusion.comp ht)
  have hinc (T : AlgebraicGroupLieAlgebra ℂ S) :
      (O.inclusion T : 𝔤) = (R).ambientPair.inclusion T := by
    have hn (W : AlgebraicGroupLieAlgebra ℂ B) :
        coordinateTangentMap Q.restriction W = Q.compactInclusion W :=
      tangentFunctional_injective
        ((coordinateTangentMap_functional Q.restriction W).trans (Q.compact_differential W).symm)
    have hm : coordinateTangentMap (R).restriction T = (R).compactInclusion T :=
      tangentFunctional_injective
        ((coordinateTangentMap_functional (R).restriction T).trans ((R).compact_differential T).symm)
    have hcomp : Q.compactInclusion (coordinateTangentMap r T) = (R).compactInclusion T := by
      calc
        Q.compactInclusion (coordinateTangentMap r T) =
            coordinateTangentMap Q.restriction (coordinateTangentMap r T) := (hn _).symm
        _ = coordinateTangentMap (r.comp Q.restriction) T :=
          (LieHom.congr_fun (coordinateTangentMap_comp Q.restriction r) T).symm
        _ = coordinateTangentMap (R).restriction T :=
          congrArg (fun q : A →ₐc[ℂ] S ↦ coordinateTangentMap q T) hr
        _ = (R).compactInclusion T := hm
    calc
      (O.inclusion T : 𝔤) = Q.ambientPair.inclusion (coordinateTangentMap r T) := by
        dsimp only [O, SectionFour.coordinateRestrictedPair, LieHom.comp_apply]
        exact LieHom.congr_fun Q.levi_inclusion (coordinateTangentMap r T)
      _ = P.inclusion (Q.compactInclusion (coordinateTangentMap r T)) :=
        LieHom.congr_fun Q.ambient_inclusion (coordinateTangentMap r T)
      _ = P.inclusion ((R).compactInclusion T) := congrArg P.inclusion hcomp
      _ = (R).ambientPair.inclusion T :=
        (LieHom.congr_fun (R).ambient_inclusion T).symm
  have hdO (T : AlgebraicGroupLieAlgebra ℂ S) (x : Q.l) :
      LinearMap.tensorComponent (tangentFunctional S T) (O.adjoint.coact x) =
        ⁅O.inclusion T, x⁆ := by
    change LinearMap.tensorComponent (tangentFunctional S T)
        (TensorProduct.map LinearMap.id r.toCoalgHom.toLinearMap (Q.leviPair.adjoint.coact x)) =
      ⁅Q.leviPair.inclusion (coordinateTangentMap r T), x⁆
    rw [LinearMap.tensorComponent_map, LinearMap.id_apply, ← coordinateTangentMap_functional,
      Q.levi_adjoint_differential]
  have hK (T : AlgebraicGroupLieAlgebra ℂ S) : O.inclusion T ∈ K := by
    change (O.inclusion T : 𝔤) ∈ (R).q
    rw [hinc, ← (R).parabolic_inclusion]
    exact ((R).parabolicPair.inclusion T).property
  letI := O.adjoint
  let M := lieStableSubcomoduleOfConnected hp hc K.toSubmodule (by
    intro T x hx
    change LinearMap.tensorComponent (tangentFunctional S T) (O.adjoint.coact x) ∈ K
    rw [hdO]
    exact K.lie_mem (hK T) hx)
  let Oq : GKCoordinates S K :=
    { inclusion :=
        { toFun := fun T ↦ ⟨O.inclusion T, hK T⟩
          map_add' := fun x y ↦ Subtype.ext (O.inclusion.map_add x y)
          map_smul' := fun c x ↦ Subtype.ext (O.inclusion.map_smul c x)
          map_lie' := Subtype.ext (O.inclusion.map_lie _ _) }
      adjoint := M.instComodule }
  have hi : K.incl.comp Oq.inclusion = O.inclusion := rfl
  have hadj : (K.incl.toLinearMap.rTensor S).comp Oq.adjoint.coact =
      O.adjoint.coact.comp K.incl.toLinearMap :=
    M.subtype.map_coact
  have hdq := adjointDifferential_of_injective O Oq K.incl Subtype.val_injective hi hadj hdO
  have hj (T : AlgebraicGroupLieAlgebra ℂ S) : j (Oq.inclusion T) = (R).parabolicPair.inclusion T := by
    apply Subtype.ext
    exact (hinc T).trans (DFunLike.congr_fun (R).parabolic_inclusion T).symm
  have hambient : corestrictRationalComodule r.toCoalgHom Q.ambientPair.adjoint =
      (R).ambientPair.adjoint := by
    letI := P.adjoint
    rw [Q.ambient_adjoint, (R).ambient_adjoint]
    change corestrictRationalComodule r.toCoalgHom
        (corestrictRationalComodule Q.restriction.toCoalgHom P.adjoint) =
      corestrictRationalComodule (R).restriction.toCoalgHom P.adjoint
    exact (corestrictRationalComodule_comp Q.restriction r P.adjoint).trans
      (congrArg (fun f : A →ₐc[ℂ] S ↦
        corestrictRationalComodule f.toCoalgHom P.adjoint) hr)
  have hbase : (Q.l.incl.toLinearMap.rTensor S).comp O.adjoint.coact =
      (R).ambientPair.adjoint.coact.comp Q.l.incl.toLinearMap := by
    apply LinearMap.ext
    intro x
    change TensorProduct.map Q.l.incl.toLinearMap LinearMap.id
        (TensorProduct.map LinearMap.id r.toCoalgHom.toLinearMap
          (Q.leviPair.adjoint.coact x)) =
      (R).ambientPair.adjoint.coact (Q.l.incl x)
    let r₀ : B →ₗ[ℂ] S := r.toCoalgHom.toLinearMap
    let F : (𝔤 ⊗[ℂ] B) →ₗ[ℂ] (𝔤 ⊗[ℂ] S) :=
      TensorProduct.map (LinearMap.id : 𝔤 →ₗ[ℂ] 𝔤) r₀
    have ht : F ((Q.l.incl.toLinearMap.rTensor B) (Q.leviPair.adjoint.coact x)) =
        F (Q.ambientPair.adjoint.coact (Q.l.incl x)) :=
      congrArg F (LinearMap.congr_fun Q.levi_adjoint x)
    have he : TensorProduct.map Q.l.incl.toLinearMap LinearMap.id
        (TensorProduct.map LinearMap.id r.toCoalgHom.toLinearMap
          (Q.leviPair.adjoint.coact x)) =
        TensorProduct.map LinearMap.id r.toCoalgHom.toLinearMap
          (Q.ambientPair.adjoint.coact (Q.l.incl x)) := by
      simpa only [F, r₀, LinearMap.comp_apply, LinearMap.rTensor_def, TensorProduct.map_map,
        LinearMap.id_comp, LinearMap.comp_id] using ht
    trace "relative parabolic: restricted Levi inclusion"
    exact he.trans (congrArg (fun c : TauCeti.Comodule ℂ S 𝔤 ↦
      c.coact (Q.l.incl x)) hambient)
  have hja : (j.toLinearMap.rTensor S).comp Oq.adjoint.coact =
      (R).parabolicPair.adjoint.coact.comp j.toLinearMap := by
    let f := Q.l.incl.toLinearMap.comp K.incl.toLinearMap
    have hf : (f.rTensor S).comp Oq.adjoint.coact =
        (R).ambientPair.adjoint.coact.comp f := by
      dsimp only [f]
      rw [LinearMap.rTensor_comp, LinearMap.comp_assoc, hadj,
        ← LinearMap.comp_assoc, hbase, LinearMap.comp_assoc]
    exact rTensor_colinear_of_injective_factor (R).q.incl.toLinearMap
      Subtype.val_injective j.toLinearMap f Oq.adjoint.coact
      (R).parabolicPair.adjoint.coact (R).ambientPair.adjoint.coact rfl
      (R).parabolic_adjoint hf
  let p := (R).projection.comp j
  have hpi : p.comp Oq.inclusion = (R).leviPair.inclusion := by
    apply LieHom.ext
    intro T
    change (R).projection (j (Oq.inclusion T)) = _
    rw [hj]
    exact DFunLike.congr_fun (R).parabolic_projection_inclusion T
  have hpa : (p.toLinearMap.rTensor S).comp Oq.adjoint.coact =
      (R).leviPair.adjoint.coact.comp p.toLinearMap := by
    letI := Oq.adjoint
    letI := (R).parabolicPair.adjoint
    letI := (R).leviPair.adjoint
    exact ((⟨(R).projection.toLinearMap, (R).projection_rational⟩ :
      TauCeti.Comodule.Hom ℂ S (R).q (R).l).comp ⟨j.toLinearMap, hja⟩).map_coact
  have ho : EnvelopingCoaction.PreservesBracket O.adjoint :=
    corestrict_preserves_bracket Q.leviPair.adjoint Q.levi_preservesBracket r
  have hq : EnvelopingCoaction.PreservesBracket Oq.adjoint :=
    EnvelopingCoaction.preservesBracket_of_injective _ _ ho K.incl Subtype.val_injective hadj
  letI : O.Presentation :=
    (inferInstance : (R).ambientPair.Presentation).subalgebra O (LieHom.ext hinc) hbase
  letI : Oq.Presentation :=
    (inferInstance : O.Presentation).subalgebra Oq hi hadj
  let N := SectionFour.relativeDataOfProjection Q.leviPair (R).leviPair O
    (SectionFour.coordinatePairRestriction Q.leviPair r) K Oq hi hadj p hpi hpa ho hq hdq
    (R).levi_preservesBracket (R).levi_adjoint_differential
  refine ⟨hcart, hpar, hlevi,
    N, rfl, fun _ ↦ rfl, hr, ?_⟩
  rw [LinearMap.range_comp, N.radical_range, ← Submodule.map_comp]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : (R).projection (j y) = 0 := hy
    exact ⟨((R).projection_kernel (j y)).mp hy', (y : Q.l).property⟩
  · rintro ⟨hu, hl⟩
    let y : K := ⟨⟨x, hl⟩, (R).radical_le_parabolic hu⟩
    have hy : (R).projection (j y) = 0 := ((R).projection_kernel (j y)).mpr hu
    exact ⟨y, hy, rfl⟩

/-- The nested normalized data are canonical once the compact groups
are determined by their Lie algebras. -/
def nestedDataOfCartans {D : CompactWeightData P}
    (C : BottomLayerCartan D R)
    (hcart : R.C = Q.C) (hpar : R.q ≤ Q.q) (hlevi : R.l ≤ Q.l) :
    SectionFour.NestedNormalizedParabolicData R Q := by
  let h := R.exists_nested_restriction Q hlevi C.leviPoints C.leviConnected
  exact R.relativeOfNestedRestrictions Q hcart hpar hlevi C.leviPoints C.leviConnected
    h.choose h.choose_spec.1

end ClassicalFPP.ProperThetaStableParabolic
