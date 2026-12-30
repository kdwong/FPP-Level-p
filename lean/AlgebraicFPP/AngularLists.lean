import AlgebraicFPP.SymmetricExponents
import ClassicalFPP.SectionNineSeparation

/-! The angular lists of Proposition 9.2, indexed by their distinct degrees. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace ClassicalFPP.SectionNine

variable {I L J : Type} [Fintype I] {a : I → L} {u : I → ℝ}

/-- The two shifts contributed by one degree. For a real factor the
two positions coincide, since the real factor contributes a single list. -/
structure AngularLists (a : I → L) (u : I → ℝ) (kind : L → FactorKind)
    (Λ t : J → ℝ) where
  paired : SymmetricExponents a u
  slot : Bool → I → J
  cover (j) : ∃ b i, slot b i = j
  spectrum (b i) : Λ (slot b i) =
    u i / (kind (a i)).scale + if b then (kind (a i)).shift else -(kind (a i)).shift
  angular (b i) : t (slot b i) =
    if b then (kind (a i)).center else -(kind (a i)).center

namespace AngularLists

variable {kind : L → FactorKind} {Λ t : J → ℝ}
  (S : AngularLists a u kind Λ t)

def ordered (k : Set.range a) : OrderedExponents a u k :=
  Classical.choice (S.paired.ordered k)

def data : SpectralData Λ t (Set.range a) where
  factor k := (S.ordered k).factor (kind k.val)
  index k b i := S.slot b ((S.ordered k).index i).val
  spectrum k b i := by
    have he := S.spectrum b ((S.ordered k).index i).val
    rw [((S.ordered k).index i).property] at he
    exact he
  angular k b i := by
    have he := S.angular b ((S.ordered k).index i).val
    rw [((S.ordered k).index i).property] at he
    exact he
  cover j := by
    obtain ⟨b,i,rfl⟩ := S.cover j
    let k : Set.range a := ⟨a i,i,rfl⟩
    refine ⟨k,b,(S.ordered k).index.symm ⟨i,rfl⟩,?_⟩
    change S.slot b ((S.ordered k).index ((S.ordered k).index.symm ⟨i,rfl⟩)).val = _
    rw [Equiv.apply_symm_apply]

theorem factor_kind (k : Set.range a) : (S.data.factor k).kind = kind k.val := rfl

theorem order (k : Set.range a) :
    Fintype.card {i // a i = k.val} = (S.data.factor k).n + 1 :=
  (S.ordered k).card

/-- Reversal of the two lists acts by negation in a fixed compact plane. -/
theorem opposite (z : J → ℝ)
    (h : ∀ k b i j, z (S.data.index k (!b) i) = -z (S.data.index k b j))
    (i : I) : z (S.slot false i) = -z (S.slot true i) := by
  let k : Set.range a := ⟨a i,i,rfl⟩
  let l := (S.ordered k).index.symm ⟨i,rfl⟩
  have hz := h k true l l
  change z (S.slot false ((S.ordered k).index l).val) =
    -z (S.slot true ((S.ordered k).index l).val) at hz
  simpa only [l, Equiv.apply_symm_apply] using hz

end AngularLists
end ClassicalFPP.SectionNine
