import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneCompactEmbedding
import AlgebraicFPP.PlaneEvaluationDifferential

/-! Evaluation on the positive component determines the entire compact picture. -/
noncomputable section
open Module Representation Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

namespace ClassicalFPP.SectionSeven.ParityTensor
variable {V Y W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup W] [Module ℂ W] {s : End ℂ V} {t : End ℂ Y}


variable {K H : Type} [Group K] [Group H] {χ : K →* ℤˣ} {ψ : H →* ℤˣ}
    {ρ : Representation ℂ K V} {σ : Representation ℂ H Y}
    {F : Type} [AddCommGroup F] [Module ℂ F] {α : Representation ℂ K F}
    {r : K} (R : Reflection χ r)


variable {e : Y →ₗ[ℂ] V} {j : K →* H} {γ : Representation ℂ H F}
    (T : Orientation χ ρ) (U : Orientation ψ σ) (hu : Preserves U.op T.op e)


variable {I J : Type} [Group I] [Group J]
    {β : Representation ℂ I W}
    {p : J →* H} {q : J →* I} {u : H → J}

open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A m n l : Type} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing m] [LieAlgebra ℂ m] [LieRing n] [LieAlgebra ℂ n] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A m} [P.Presentation]
    {X : Representations.{0} P} {a : J →* WithConv (A →ₐ[ℂ] ℂ)}
    {θ : I →* ℤˣ}
    {δ : n →ₗ⁅ℂ⁆ End ℂ Y} {ω : l →ₗ⁅ℂ⁆ End ℂ W}
    {g : X.V →ₗ[ℂ] V ⊗[ℂ] W}

structure TensorFrame (P : GKCoordinates A m) [P.Presentation]
    (a : J →* WithConv (A →ₐ[ℂ] ℂ)) (p : J →* H) (q : J →* I)
    (σ : Representation ℂ H Y) (δ : n →ₗ⁅ℂ⁆ End ℂ Y)
    (β : Representation ℂ I W) (ω : l →ₗ⁅ℂ⁆ End ℂ W) where
  pair : Representations.{0} P
  equiv : pair.V ≃ₗ[ℂ] Y ⊗[ℂ] W
  lie : m →ₗ⁅ℂ⁆ n × l
  onto : Function.Surjective lie
  compact : ∀ c v, equiv (atPoint (a c).ofConv pair.coaction v) =
    TensorProduct.map (σ (p c)) (β (q c)) (equiv v)
  action : ∀ z v, equiv (pair.action z v) =
    (δ (lie z).1).rTensor W (equiv v) + (ω (lie z).2).lTensor Y (equiv v)

variable (D : TensorFrame P a p q σ δ β ω)
    (ha : SeparatingPointFamily fun c ↦ (a c).ofConv)
    (hj : ∀ k, ψ (j k) = χ k) (hc : ∀ c, ψ (p c) = θ (q c))
    (hon : ∀ h b, ψ h = θ b → ∃ c, p c = h ∧ q c = b)
    (C : CompactSquare j ρ σ e ψ p q u β ((pointRepresentation X.coaction).comp a) g)
    {L : LieSubalgebra ℂ m} (hs : L.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)

include R hj C hu ha hc hon hs in
theorem TensorFrame.embedding
    (hr : AmbientRestriction j ρ σ e ψ (fun h ↦ atPoint (a (u h)).ofConv X.coaction))
    (hL : ∀ z : L, ∃ b : End ℂ (V ⊗[ℂ] W), (∀ x, g (X.action z.val x) = b (g x)) ∧
      ∀ v, e.rTensor W (D.equiv (D.pair.action z.val v)) = b (e.rTensor W (D.equiv v))) :
    ∃ f : X.V →ₗ[ℂ] Y ⊗[ℂ] W, Function.Injective f ∧ (∀ x, e.rTensor W (f x) = g x) ∧
      Paired f ((pointRepresentation X.coaction).comp a) X.action ψ σ δ θ β ω := by
  obtain ⟨f,hf,he,hk⟩ := C.embedding R T U hu hj hr
  let t := D.equiv.symm.toLinearMap.comp f
  have ht (x : X.V) : D.equiv (t x) = f x := D.equiv.apply_symm_apply _
  let ev := (e.rTensor W).comp D.equiv.toLinearMap
  have hd (v : D.pair.V) (hv : ∀ c, ev (atPoint (a c).ofConv D.pair.coaction v) = 0) : v = 0 := by
    apply D.equiv.injective
    rw [map_zero]
    apply C.target_separates R hj
    intro c
    rw [← D.compact]
    exact hv c
  have hc' (c : J) (x : X.V) : t (atPoint (a c).ofConv X.coaction x) =
      atPoint (a c).ofConv D.pair.coaction (t x) := by
    apply D.equiv.injective
    rw [D.compact,ht,ht]
    exact hk c x
  have hz (z : L) (x : X.V) :
      ev (t (X.action z.val x)) = ev (D.pair.action z.val (t x)) := by
    obtain ⟨b,hb,ht'⟩ := hL z
    change e.rTensor W (D.equiv (t _)) = e.rTensor W (D.equiv _)
    rw [ht',ht,ht,he,he,hb]
  have h₀ (z : m) (v : X.V) : f (X.action z v) =
      (δ (D.lie z).1).rTensor W (f v) + (ω (D.lie z).2).lTensor Y (f v) := by
    rw [← ht,differential a ha X D.pair ev hd hs t hc' hz,D.action,ht]
  refine ⟨f,hf,he,?_,?_,?_,?_⟩
  · intro h b hh
    obtain ⟨c,rfl,rfl⟩ := hon h b hh
    exact ⟨c,hk c⟩
  · intro x y
    obtain ⟨z,hz⟩ := D.onto (x,y)
    exact ⟨z,fun v ↦ by rw [h₀,hz]⟩
  · exact fun c ↦ ⟨_,_,hc c,hk c⟩
  exact fun z ↦ ⟨_,_,h₀ z⟩

#print axioms TensorFrame.embedding
end ClassicalFPP.SectionSeven.ParityTensor
