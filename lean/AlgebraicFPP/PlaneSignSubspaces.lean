import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneSignsParity

noncomputable section
open scoped Classical TensorProduct
open CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 2100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine.TypeBD.Matrices
open Finset
variable {m : ℕ}

namespace PlaneSigns
variable {β V : Type} [AddCommGroup V] [Module ℂ V]
    (e : Module.Basis (PlaneSigns (m+1) × β) ℂ V)

def embed (b : Bool) (t : Signs (m+1) × β) : PlaneSigns (m+1) × β :=
  (sector b t.1,t.2)

theorem embed_injective (b : Bool) : Function.Injective (embed (m := m) (β := β) b) :=
  fun _ _ h ↦ Prod.ext (sector_injective b (congrArg Prod.fst h)) (congrArg (fun z : PlaneSigns (m+1) × β ↦ z.2) h)

theorem in_range (b : Bool) (t : PlaneSigns (m+1) × β) :
    t ∈ Set.range (embed b) ↔ ∏ i, t.1.val i = if b then -1 else 1 := by
  rw [← in_sector]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.1,rfl⟩
  · rintro ⟨y,hy⟩
    exact ⟨(y,t.2),Prod.ext hy rfl⟩

/-- The two complementary spaces correspond to the two possible
products of signs in the basis of plane weights. -/
def space (b : Bool) : Submodule ℂ V :=
  Submodule.span ℂ (Set.range (fun y ↦ e (embed b y)))

theorem complementary : IsCompl (space e false) (space e true) := by
  have hi (b : Bool) : space e b =
      Submodule.span ℂ (e '' Set.range (embed b)) := by
    rw [space,← Set.range_comp]
    rfl
  rw [hi,hi]
  apply e.linearIndependent.isCompl_span_image e.span_eq
  constructor
  · rw [Set.disjoint_left]
    intro t ht h
    rw [in_range] at h ht
    change (∏ i, t.1.val i) = 1 at ht
    change (∏ i, t.1.val i) = -1 at h
    norm_num [ht] at h
  · rw [codisjoint_iff]
    ext t
    change t ∈ Set.range (embed false) ∪ Set.range (embed true) ↔ t ∈ Set.univ
    rw [Set.mem_union,in_range,in_range,iff_true_intro (Set.mem_univ t),iff_true]
    exact product_alternative t.1

def basis (b : Bool) : Module.Basis (Signs (m+1) × β) ℂ (space e b) :=
  Module.Basis.span (e.linearIndependent.comp _ (embed_injective b))

theorem basis_coe (b : Bool) (t : Signs (m+1) × β) :
    (basis e b t).val = e (embed b t) :=
  Module.Basis.coe_span_apply _ t

theorem contains (b : Bool) (t : PlaneSigns (m+1) × β)
    (h : ∏ i, t.1.val i = if b then -1 else 1) : e t ∈ space e b := by
  obtain ⟨y,rfl⟩ := (in_range b t).mpr h
  exact Submodule.subset_span ⟨y,rfl⟩

end PlaneSigns

end ClassicalFPP.SectionNine.TypeBD.Matrices
