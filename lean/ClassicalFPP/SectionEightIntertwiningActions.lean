import ClassicalFPP.SectionEightPlaneActions
import ClassicalFPP.SectionEightAreaMorphisms

/-! Rank-one maps normalized on the inducing character. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
namespace ClassicalFPP.SectionEight
open Signed PlaneOperators SectionNine
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
variable {K g W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [AddCommGroup W] [Module ℂ W]
  {P : HarishChandraPair K g} {M N : HC.{u} P} {τ : Representation ℂ K W}
  {n : ℕ} {c : ℝ} {x : Fin (n+1) → ℝ} {X : W → g}
  {U : Fin (n+1) → τ.IntertwiningMap M.obj.compactAction}
  {V : Fin (n+1) → τ.IntertwiningMap N.obj.compactAction}
  {s : M.obj.V} {t : N.obj.V}
local notation "I" => Fin (n+1)
local notation "l" => Fin.last n

/-- The exchange identity comes from applying the same Lie element to
the normalized character vectors on both sides. -/
theorem exchange_identity (i : Fin n) (p : M ⟶ N) (hp : GK.linear p.hom s = t)
    (hs : ∀ f : I → ℝ, f i.castSucc = f i.succ →
      ∀ v, GK.linear p.hom (areaMap U f v) = areaMap V f v)
    (hX : ∀ v, M.obj.lieAction (X v) s = areaMap U (planeCoefficients c (x ∘ adjacent i)) v)
    (hY : ∀ v, N.obj.lieAction (X v) t = areaMap V (planeCoefficients c x) v) :
    let u := x i.succ - x i.castSucc
    let d := plane i.castSucc - plane i.succ
    ∀ v, GK.linear p.hom (areaMap U ((4+2*u) • d) v) = areaMap V ((4-2*u) • d) v := by
  letI := Module.restrictScalars ℝ ℂ N.obj.V
  intro u d v
  refine exchange_of_action (areaEvaluation p U v) (areaEvaluation (𝟙 N) V v)
    c x i (fun f hf ↦ hs f hf v) ?_
  change GK.linear p.hom (areaMap U (planeCoefficients c (x ∘ adjacent i)) v) =
    areaMap V (planeCoefficients c x) v
  rw [← hX,← hY,GK.lie,hp]

/-- The analogous end identity only uses the spectator planes. -/
theorem end_identity (p : M ⟶ N) (hp : GK.linear p.hom s = t)
    (hs : ∀ f : I → ℝ, f l = 0 → ∀ v, GK.linear p.hom (areaMap U f v) = areaMap V f v)
    (hX : ∀ v, M.obj.lieAction (X v) s = areaMap U (planeCoefficients c (lastChange x)) v)
    (hY : ∀ v, N.obj.lieAction (X v) t = areaMap V (planeCoefficients c x) v) :
    ∀ v, GK.linear p.hom (areaMap U ((c + -x l) • plane l) v) =
      areaMap V ((c - -x l) • plane l) v := by
  letI := Module.restrictScalars ℝ ℂ N.obj.V
  intro v
  refine end_of_action (areaEvaluation p U v) (areaEvaluation (𝟙 N) V v)
    c x (fun f hf ↦ hs f hf v) ?_
  change GK.linear p.hom (areaMap U (planeCoefficients c (lastChange x)) v) =
    areaMap V (planeCoefficients c x) v
  rw [← hX,← hY,GK.lie,hp]

end ClassicalFPP.SectionEight
