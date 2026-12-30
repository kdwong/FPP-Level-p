import ClassicalFPP.SectionEightPlaneRestriction

/-! Products of elementary morphisms in the ABPTV Harish–Chandra category.
The specified compact maps need not be a basis of the multiplicity space. -/
noncomputable section
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
namespace ClassicalFPP.SectionEight
open Signed PlaneOperators
set_option autoImplicit false
set_option maxHeartbeats 700000

universe u
variable {K g W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [AddCommGroup W] [Module ℂ W]
  {P : HarishChandraPair K g} {M N J : HC.{u} P} {τ : Representation ℂ K W}
  {n : ℕ} {c a : ℝ} {ξ : Fin (n+1) → ℝ}
local notation "I" => Fin (n+1)
local notation "l" => Fin.last n

/-- A real combination of the compact intertwining maps associated to the planes. -/
def areaMap (U : I → τ.IntertwiningMap M.obj.compactAction) (y : I → ℝ) :
    τ.IntertwiningMap M.obj.compactAction := ∑ i, (y i : ℂ) • U i

theorem areaMap_apply (U : I → τ.IntertwiningMap M.obj.compactAction) (y : I → ℝ) (v : W) :
    areaMap U y v = ∑ i, (y i : ℂ) • U i v := by
  rw [areaMap,Representation.IntertwiningMap.sum_apply]
  rfl

/-- Evaluation after a morphism of Harish–Chandra modules is real linear
in the coefficients of the area forms. -/
def areaEvaluation (q : M ⟶ N) (U : I → τ.IntertwiningMap M.obj.compactAction) (v : W) :
    letI := Module.restrictScalars ℝ ℂ N.obj.V
    (I → ℝ) →ₗ[ℝ] N.obj.V := by
  letI := Module.restrictScalars ℝ ℂ N.obj.V
  refine ⟨⟨fun y ↦ GK.linear q.hom (areaMap U y v),?_⟩,?_⟩
  · intro x y
    simp only [areaMap_apply,Pi.add_apply,Complex.ofReal_add,add_smul,Finset.sum_add_distrib,map_add]
  intro r y
  change GK.linear q.hom (areaMap U (r • y) v) = (r:ℂ) • GK.linear q.hom (areaMap U y v)
  rw [← map_smul,areaMap_apply,areaMap_apply,Finset.smul_sum]
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,mul_smul]

/-- A single reduced factorization starting at the given module.
Each elementary morphism is required to satisfy the fixed-space and
differential identities only at its own exponent. -/
inductive AreaFactorization (ξ : Fin (n+1) → ℝ) (c a : ℝ)
    (U : Fin (n+1) → τ.IntertwiningMap M.obj.compactAction) :
    Signed n → (N : HC.{u} P) → (M ⟶ N) →
      (Fin (n+1) → τ.IntertwiningMap N.obj.compactAction) → Prop where
  | one : AreaFactorization ξ c a U (neutral n) M (𝟙 M) U
  | pair {w : Signed n} {N J : HC.{u} P} {q : M ⟶ N}
      {V : I → τ.IntertwiningMap N.obj.compactAction}
      {Z : I → τ.IntertwiningMap J.obj.compactAction} (i : Fin n) (hi : Falls w i)
      (prev : AreaFactorization ξ c a U (swap w i) N q V) (p : N ⟶ J)
      (fixed : ∀ f : I → ℝ, f i.castSucc = f i.succ →
        ∀ v, GK.linear p.hom (areaMap V f v) = areaMap Z f v)
      (diff : let u := act w ξ i.succ - act w ξ i.castSucc
              let e := plane i.castSucc - plane i.succ
              ∀ v, GK.linear p.hom (areaMap V ((4 + 2*u) • e) v) =
                areaMap Z ((4 - 2*u) • e) v) :
      AreaFactorization ξ c a U w J (q ≫ p) Z
  | last {w : Signed n} {N J : HC.{u} P} {q : M ⟶ N}
      {V : I → τ.IntertwiningMap N.obj.compactAction}
      {Z : I → τ.IntertwiningMap J.obj.compactAction} (hl : EndFalls w)
      (prev : AreaFactorization ξ c a U (flip w) N q V) (p : N ⟶ J)
      (fixed : ∀ f : I → ℝ, f l = 0 → ∀ v, GK.linear p.hom (areaMap V f v) = areaMap Z f v)
      (diff : let u := -act w ξ l
              ∀ v, GK.linear p.hom (areaMap V ((c+u) • plane l) v) = areaMap Z ((c-u) • plane l) v)
      (origin : c = 0 → -act w ξ l = 0 →
        ∀ v, GK.linear p.hom (areaMap V (plane l) v) = areaMap Z (a • plane l) v) :
      AreaFactorization ξ c a U w J (q ≫ p) Z

/-- The restriction of the composite is independent of the chosen reduced
expression. Only one expression for the given morphism is needed. -/
theorem AreaFactorization.apply {U : I → τ.IntertwiningMap M.obj.compactAction}
    {w : Signed n} {q : M ⟶ N} {V : I → τ.IntertwiningMap N.obj.compactAction}
    (h : AreaFactorization ξ c a U w N q V) (hc : 0 ≤ c)
    (hξ : Antitone ξ) (hn : ∀ j, 0 ≤ ξ j) (y : I → ℝ) (v : W) :
    GK.linear q.hom (areaMap U y v) = areaMap V (product hc a w ξ y) v := by
  let F := canonical n hc a
  change _ = areaMap V (F.normalized w ξ y) v
  induction h with
  | one => rw [F.identity ξ hξ hn]; rfl
  | @pair w N J q V Z i hi _ p hs hd ih =>
    let := Module.restrictScalars ℝ ℂ J.obj.V
    change GK.linear p.hom (GK.linear q.hom (areaMap U y v)) = _
    rw [ih,F.pair_comp w i hi ξ hξ hn,LinearMap.comp_apply]
    exact exchange_restriction (areaEvaluation p V v) (areaEvaluation (𝟙 J) Z v)
      i (sub_nonneg.mpr (act_mono hξ hn w _ _ hi.le)) (fun f hf ↦ hs f hf v)
      (hd v) (F.normalized (swap w i) ξ y)
  | @last w N J q V Z hl _ p hs hd h₀ ih =>
    let := Module.restrictScalars ℝ ℂ J.obj.V
    change GK.linear p.hom (GK.linear q.hom (areaMap U y v)) = _
    rw [ih,F.last_comp w hl ξ hξ hn,LinearMap.comp_apply]
    exact end_restriction (areaEvaluation p V v) (areaEvaluation (𝟙 J) Z v)
      hc (neg_nonneg.mpr (act_last_nonpos hn w hl)) a (fun f hf ↦ hs f hf v)
      (hd v) (fun h e ↦ h₀ h e v) (F.normalized (flip w) ξ y)

end ClassicalFPP.SectionEight
