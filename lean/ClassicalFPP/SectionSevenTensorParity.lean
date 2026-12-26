import ClassicalFPP.SectionSevenParity

/-! Multiplication of orientation signs on the inducing fibre. -/

noncomputable section
open Module Representation
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace ClassicalFPP.SectionSeven
namespace Orientation

variable {G H K V W : Type*} [Group G] [Group H] [Group K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
  {χ ψ : G →* ℤˣ} {r : G}

/-- From the two discrete-series orientations on the positive
component and the reflection interchanging them, one obtains the
orientation involution for a single plane. -/
def ofHalves (R : Reflection χ r)
    (U W : Subrepresentation (ρ.comp χ.ker.subtype))
    (hc : IsCompl U.toSubmodule W.toSubmodule)
    (forward : ∀ v ∈ U.toSubmodule, ρ r v ∈ W.toSubmodule)
    (back : ∀ v ∈ W.toSubmodule, ρ r v ∈ U.toSubmodule) :
    Orientation χ ρ := by
  let p := U.toSubmodule.projectionOnto W.toSubmodule hc
  let F := (2 : ℂ) • (U.toSubmodule.subtype.comp p) - LinearMap.id
  have h₁ (v : V) (hv : v ∈ U.toSubmodule) : F v = v := by
    have he : p v = ⟨v, hv⟩ := Submodule.projectionOnto_apply_left hc ⟨v, hv⟩
    change (2 : ℂ) • (p v).val - v = v
    rw [he, two_smul, add_sub_cancel_right]
  have h₂ (v : V) (hv : v ∈ W.toSubmodule) : F v = -v := by
    change (2 : ℂ) • (p v).val - v = -v
    rw [show p v = 0 from Submodule.projectionOnto_apply_of_mem_right hc hv]
    simp
  have hp (g : G) (hg : χ g = 1) (x) : F (ρ g x) = ρ g (F x) := by
    obtain ⟨u, w, rfl, _⟩ := Submodule.existsUnique_add_of_isCompl hc x
    have hu : ρ g u.val ∈ U.toSubmodule := U.apply_mem_toSubmodule ⟨g,hg⟩ u.property
    have hw : ρ g w.val ∈ W.toSubmodule := W.apply_mem_toSubmodule ⟨g,hg⟩ w.property
    rw [map_add, map_add, h₁ _ hu, h₂ _ hw,
      map_add F, h₁ _ u.property, h₂ _ w.property, map_add, map_neg]
  have hn (x) : F (ρ r x) = -(ρ r (F x)) := by
    obtain ⟨u, w, rfl, _⟩ := Submodule.existsUnique_add_of_isCompl hc x
    rw [map_add, map_add, h₂ _ (forward _ u.property), h₁ _ (back _ w.property),
      map_add F, h₁ _ u.property, h₂ _ w.property, map_add, map_neg, neg_add, neg_neg]
  refine ⟨F, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    obtain ⟨u, w, rfl, _⟩ := Submodule.existsUnique_add_of_isCompl hc x
    change F (F _) = _
    rw [map_add, h₁ _ u.property, h₂ _ w.property, map_add, h₁ _ u.property, map_neg,
      h₂ _ w.property, neg_neg]
    rfl
  intro g x
  rcases Int.units_eq_one_or (χ g) with hg | hg
  · rw [hg, signValue_one, one_smul, hp g hg]
  have h := hp (g*r) (by rw [map_mul, hg, R.sign, Int.units_mul_self]) (ρ r x)
  rw [hn] at h
  simpa only [hg, signValue_neg, neg_one_smul, map_mul, End.mul_apply, R.twice, map_neg] using h

def pull (T : Orientation χ ρ) (j : H →* G) :
    Orientation (χ.comp j) (ρ.comp j) :=
  ⟨T.op, T.square, fun h x ↦ T.twist (j h) x⟩

/-- For two factors on the same group the character of the tensor
involution is the product of the two determinant signs. -/
def tensor (T : Orientation χ ρ) (S : Orientation ψ σ) :
    Orientation (χ * ψ) (ρ.tprod σ) where
  op := TensorProduct.map T.op S.op
  square := by
    apply TensorProduct.ext'
    intro v w
    simp only [End.mul_apply, TensorProduct.map_tmul, End.one_apply]
    rw [← End.mul_apply, T.square, End.one_apply, ← End.mul_apply, S.square, End.one_apply]
  twist k x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add, smul_add]
    | tmul v w =>
      simp only [Representation.tprod_apply, TensorProduct.map_tmul, T.twist, S.twist, MonoidHom.mul_apply,
        signValue_mul, TensorProduct.smul_tmul_smul]

theorem tensor_eigen (T : Orientation χ ρ) (S : Orientation ψ σ)
    {v : V} {w : W} {a b : ℤˣ} (hv : T.op v = signValue a • v)
    (hw : S.op w = signValue b • w) :
    (T.tensor S).op (v ⊗ₜ[ℂ] w) = signValue (a*b) • (v ⊗ₜ[ℂ] w) := by
  rw [tensor, TensorProduct.map_tmul, hv, hw, signValue_mul, TensorProduct.smul_tmul_smul]

/-- Products restricted to the subgroup of positive product of
determinants. Neither individual determinant is required positive. -/
def external (T : Orientation χ ρ) {ψ' : H →* ℤˣ} {σ' : Representation ℂ H W}
    (S : Orientation ψ' σ') :
    Orientation ((χ.comp (MonoidHom.fst G H)) * (ψ'.comp (MonoidHom.snd G H)))
      (Representation.tprod (ρ.comp (MonoidHom.fst G H))
        (σ'.comp (MonoidHom.snd G H))) :=
  (T.pull (MonoidHom.fst G H)).tensor (S.pull (MonoidHom.snd G H))

end Orientation
end ClassicalFPP.SectionSeven
