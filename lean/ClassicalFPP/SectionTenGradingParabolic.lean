import ClassicalFPP.ProjectedParameterParabolic

/-! A grading with a specified coordinate algebra of the compact stabilizer. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionTen
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g B : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [CommRing B] [HopfAlgebra ℂ B]
  (P : CartanPair A g) (C : PositiveCartan (ℂ ⊗[ℝ] g)) (H : C.h)
local notation "𝔤" => ℂ ⊗[ℝ] g

/-- A proper nonnegative root sum stable under the Cartan involution
defines a parabolic for any presentation of the compact stabilizer.
Stability of the full Cartan subalgebra is unnecessary. -/
def ofStabilizer
    (hI : ∃ x : P.kReal, H.val = Complex.I ⊗ₜ[ℝ] x.val)
    (hr : ∀ α : C.h.root, (α.val H).im = 0)
    (ha : ∀ α : C.h.root, C.rootBase.IsPos α → 0 ≤ (α.val H).re)
    (hp : nonnegativeRootSubalgebra C.h H ≠ ⊤)
    (ht : ∀ x, P.theta.toLinearMap.baseChange ℂ x ∈ nonnegativeRootSubalgebra C.h H ↔
      x ∈ nonnegativeRootSubalgebra C.h H)
    (f : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B) (hs : Function.Surjective f)
    (hf : RingHom.ker f.toAlgHom.toRingHom = rationalStabilizerIdeal P.adjoint.coact H.val) :
    ProperThetaStableParabolic P B := by
  let _ : Module.Free ℂ B := Module.Free.of_divisionRing ℂ B
  let _ : Module.Flat ℂ B := Module.Flat.of_free
  let K : GKCoordinates B 𝔤 :=
    { inclusion := P.inclusion.comp (coordinateTangentMap f)
      adjoint := letI := P.adjoint; Corestrict (M := 𝔤) f.toCoalgHom }
  let r : GKCoordinates.CompactRestriction P.pairCoordinates K :=
    { coordinate := f
      tangent := coordinateTangentMap f
      inclusion_eq := rfl
      tangent_eq D := (coordinateTangentMap_functional f D).symm
      adjoint_eq := rfl }
  have fix : K.adjoint.coact H.val = H.val ⊗ₜ[ℂ] (1 : B) :=
    (rationalStabilizerIdeal_le_ker_iff P.adjoint.coact H.val f.toAlgHom).mp hf.symm.le
  let q := nonnegativeRootSubalgebra C.h H
  let l := zeroRealRootSubalgebra C.h H
  let u := positiveRootSubalgebra C.h H
  let _ := K.adjoint
  let Q := fixedCartanRootSubcomodule r C.h H fix q {z | 0 ≤ z.re} (by
    simp only [q,nonnegativeRootSubalgebra,LieSubmodule.iSup_toSubmodule,Set.mem_ofPred_eq])
  let L := fixedCartanRootSubcomodule r C.h H fix l {z | z.re = 0}
    (zeroRealRootSubalgebra_toSubmodule C.h H)
  let U := fixedCartanRootSubcomodule r C.h H fix u {z | 0 < z.re} (by
    simp only [u,positiveRootSubalgebra,LieSubmodule.iSup_toSubmodule,Set.mem_ofPred_eq])
  let j : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆ l :=
    { toFun D := ⟨K.inclusion D,fixedCartan_inclusion_mem_zeroRealRoot r C.h H fix D⟩
      map_add' D E := Subtype.ext (K.inclusion.map_add D E)
      map_smul' z D := Subtype.ext (K.inclusion.map_smul z D)
      map_lie' := fun {D E} ↦ Subtype.ext (K.inclusion.map_lie D E) }
  let m : LieSubmodule ℂ q 𝔤 :=
    { toSubmodule := u.toSubmodule
      lie_mem := fun {Y} {_v} hv ↦ nonnegative_lie_positive C.h H Y.property hv }
  exact
    { C := C
      grading := H
      imaginary_compact := hI
      grading_real := hr
      adapted := ha
      q := q
      l := l
      parabolic_space := nonnegativeRootSubalgebra_root_space C.h H
      levi_space := zeroRealRootSubalgebra_root_space C.h H
      proper := hp
      theta_stable := ht
      cartan_le_levi := cartan_le_zeroRealRootSubalgebra C.h H
      levi_le_parabolic := zeroRealRootSubalgebra_le_nonnegative C.h H
      projection := nonnegativeRootLeviProjection C.h H
      projection_levis := nonnegativeRootLeviProjection_left C.h H
      projection_kernel := nonnegativeRootLeviProjection_kernel C.h H
      restriction := f
      restriction_surjective := hs
      restriction_kernel := hf
      compactInclusion := coordinateTangentMap f
      compact_differential := coordinateTangentMap_functional f
      ambientPair := K
      parabolicPair := { inclusion := (LieSubalgebra.inclusion
        (zeroRealRootSubalgebra_le_nonnegative C.h H)).comp j, adjoint := Q.instComodule }
      leviPair := { inclusion := j, adjoint := L.instComodule }
      ambient_inclusion := rfl
      ambient_adjoint := rfl
      parabolic_inclusion := rfl
      levi_inclusion := rfl
      parabolic_adjoint := Q.subtype.map_coact
      levi_adjoint := L.subtype.map_coact
      radicalCoaction := U.instComodule
      radical_adjoint := U.subtype.map_coact
      radicalAction := LieModule.toEnd ℂ q m
      radical_lie := fun _ _ ↦ rfl }

end ClassicalFPP.SectionTen
