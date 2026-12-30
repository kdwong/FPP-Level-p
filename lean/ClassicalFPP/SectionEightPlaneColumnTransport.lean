import ClassicalFPP.SectionEightCharacterAction
import ClassicalFPP.SectionEightPlaneActions
import ClassicalFPP.ShiftedAlternantCoordinates

/-! Transformation of the individual complex multiplicity coordinates. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
open scoped Classical
namespace ClassicalFPP.SectionEight
open Signed PlaneOperators SectionNine ShiftedAlternant
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {K g W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [AddCommGroup W] [Module ℂ W]
  {P : HarishChandraPair K g} {τ : Representation ℂ K W}
  {n : ℕ} {c : ℝ}
local notation "I" => Fin (n+1)
local notation "l" => Fin.last n

variable {M N : HC.{u} P}
  (T : (Fin (n+1) → ℂ) ≃ₗ[ℂ] τ.IntertwiningMap M.obj.compactAction)
  (U : (Fin (n+1) → ℂ) ≃ₗ[ℂ] τ.IntertwiningMap N.obj.compactAction)
  (b : N.obj.V →ₗ[ℂ] ℂ) (e : Fin (n+1) → W)
  (hb : ∀ y i, b (U y (e i)) = y i) (p : M ⟶ N)
  {s : M.obj.V} {t : N.obj.V} (hp : GK.linear p.hom s = t)
  (X : W → g) {x y : Fin (n+1) → ℝ}

/-- Evaluation of a transported area coefficient at the $k$-th plane. -/
def columnEntry (k : I) : (I → ℂ) →ₗ[ℂ] ℂ where
  toFun z := b (GK.linear p.hom (T z (e k)))
  map_add' z w := by
    rw [map_add]
    change b (GK.linear p.hom (T z (e k) + T w (e k))) = _
    rw [map_add,map_add]
  map_smul' a z := by
    rw [map_smul]
    change b (GK.linear p.hom (a • T z (e k))) = _
    rw [map_smul,map_smul,RingHom.id_apply]

include hb in
theorem columnEntry_fixed (f : I → ℝ)
    (hf : ∀ v, GK.linear p.hom (areaMap (planeMaps T) f v) = areaMap (planeMaps U) f v) (k : I) :
    columnEntry T b e p k (fun j ↦ (f j : ℂ)) = (f k : ℂ) := by
  change b (GK.linear p.hom (T _ (e k))) = _
  rw [← areaMap_planeMaps,hf,areaMap_planeMaps,hb]

include hb hp in
theorem columnEntry_character
    (hs : ∀ v, M.obj.lieAction (X v) s = areaMap (planeMaps T) (planeCoefficients c x) v)
    (ht : ∀ v, N.obj.lieAction (X v) t = areaMap (planeMaps U) (planeCoefficients c y) v)
    (k : I) :
    columnEntry T b e p k (fun j ↦ (planeCoefficients c x j : ℂ)) =
      (planeCoefficients c y k : ℂ) := by
  change b (GK.linear p.hom (T _ (e k))) = _
  rw [← areaMap_planeMaps,← hs,GK.lie,hp,ht,areaMap_planeMaps,hb]

include hb in
theorem columnEntry_natural {z w : I → ℂ}
    (h : ∀ v, GK.linear p.hom (T z v) = U w v) (k : I) : columnEntry T b e p k z = w k := by
  change b (GK.linear p.hom (T z (e k))) = _
  rw [h,hb]

end ClassicalFPP.SectionEight
