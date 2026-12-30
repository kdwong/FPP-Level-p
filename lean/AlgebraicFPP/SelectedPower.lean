import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.LeviPowerAdjoint
import AlgebraicFPP.RadicalCoordinate
import ClassicalFPP.BottomLayerApplications

/-! A coordinate on the zero-grade subspace must vanish if
every Cartan-involution invariant character has a zero coordinate. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.BottomLayerCartan

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "𝔤" => ℂ ⊗[ℝ] g₀

open SectionThree SectionSix Module

variable {X : HC.{0} ρP.pair} (I : ABPTV.BottomLayerInput C X) (h23 : ABPTV.Theorem23Statement P)

local notation "Z" => I.selectedLevi h23
local notation "ψ" => ((Z).parameter + Q.rhoU)

theorem selected_character_equality
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter) :
    Q.C.centralCharacter (ψ) = Λ.centralCharacter := by
  let : Nontrivial X.obj.V := I.irreducible.1
  obtain ⟨z,hz⟩ := exists_ne (0 : X.obj.V)
  ext a
  exact smul_left_injective ℂ hz (((Z).character_shift a z).symm.trans (hχ a z))

theorem selected_vanishing_coordinate {T : Type} [Fintype T] [DecidableEq T]
    (hC : P.StableCartan Q.C) (e : Basis T ℂ (Dual ℂ Q.C.h))
    (ho : ∀ x : Dual ℂ Q.C.h, Q.C.centralCharacter (x.comp C.thetaCartan) =
      Q.C.centralCharacter x → ∃ i, e.repr x i = 0)
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter) :
    ∃ i, e.repr (ψ) i = 0 ∧ e.repr Q.rhoU i = 0 := by
  let : Nontrivial (Z).inducing.V := (Z).irreducible.1
  obtain ⟨b,hb⟩ := (I.selectedLevi_hermiticity h23).mp ⟨H,hH⟩
  apply fixed_zero_coordinate (fun i ↦ e.repr (ψ) i) (fun i ↦ e.repr Q.rhoU i)
  intro n
  have he := C.selected_character_equality I h23 Λ hχ
  have ht := Q.determinantPower_theta C (Z).inducing (Z).parameter (Z).character b hb hC Λ he n
  obtain ⟨i,hi⟩ := ho _ ht
  exact ⟨i, by simpa only [map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] using hi⟩

theorem selected_zero_grade {T E : Type} [Fintype T] [DecidableEq T]
    (hC : P.StableCartan Q.C) (e : Basis T ℂ (Dual ℂ Q.C.h))
    (he : Set.range Q.C.rootSystem.root = compactRowCoordinateRoots E e)
    (ho : ∀ x : Dual ℂ Q.C.h, Q.C.centralCharacter (x.comp C.thetaCartan) =
      Q.C.centralCharacter x → ∃ i, e.repr x i = 0)
    (H₀ : Q.C.h) (c : T → ℝ)
    (hn : ∀ i, 0 ≤ c i) (hg : ∀ i, (e i H₀).re = c i)
    (hpos : ∀ α, 0 < (Q.C.rootSystem.root α H₀).re → 0 < (Q.C.rootSystem.root α Q.grading).re)
    (hz : ∃ j, c j = 0)
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (Λ : Q.C.DominantRealParameter) (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter) :
    ∃ i, c i = 0 ∧ (e.repr (ψ) i).re = 0 := by
  obtain ⟨i,hi,hr⟩ := C.selected_vanishing_coordinate I h23 hC e ho H hH Λ hχ
  obtain ⟨j,hj⟩ := hz
  refine ⟨i,?_,congrArg Complex.re hi⟩
  apply le_antisymm _ (hn i)
  by_contra! hp
  have h := positive_rhoU_coordinate Q e he H₀ hpos
    (i := i) (j := j) (by rwa [hg]) (by rwa [hg])
  rw [hr] at h
  exact lt_irrefl _ h

end ClassicalFPP.BottomLayerCartan
