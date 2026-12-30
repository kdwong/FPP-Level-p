import SharedGK.Modules.Basic
import ClassicalFPP.SectionSevenSplitting
import ClassicalFPP.InvolutionProjection
import Mathlib.RepresentationTheory.Coinduced

/-! The orientation involution on parabolically induced sections. -/

noncomputable section
open Representation Module
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.SectionSeven

/-- The eigenvalue of an orientation, as a complex scalar. -/
def signValue (s : ℤˣ) : ℂ := (s.val : ℂ)

@[simp] theorem signValue_one : signValue 1 = 1 := by simp [signValue]
@[simp] theorem signValue_neg : signValue (-1) = -1 := by simp [signValue]
@[simp] theorem signValue_mul (a b : ℤˣ) :
    signValue (a * b) = signValue a * signValue b := by simp [signValue]

theorem signValue_square (a : ℤˣ) : signValue a * signValue a = 1 := by
  rw [← signValue_mul, Int.units_mul_self, signValue_one]

variable {G P V Y : Type*} [Group G] [Group P]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
    {ρ : Representation ℂ G V} {χ : G →* ℤˣ} {r : G}

/-- The involution has the prescribed sign under every component. -/
structure Orientation (χ : G →* ℤˣ) (ρ : Representation ℂ G V) where
  op : End ℂ V
  square : op * op = 1
  twist : ∀ g x, op (ρ g x) = signValue (χ g) • ρ g (op x)

namespace Orientation

variable (T : Orientation χ ρ)

def part (ε : ℂ) : Subrepresentation (ρ.comp χ.ker.subtype) where
  toSubmodule := T.op.eigenspace ε
  apply_mem_toSubmodule := by
    intro g x hx
    change ρ g.val x ∈ T.op.eigenspace ε
    rw [End.mem_eigenspace_iff, T.twist, show χ g.val = 1 from g.property,
      signValue_one, one_smul, End.mem_eigenspace_iff.mp hx, map_smul]

theorem swap (R : Reflection χ r) (ε : ℂ) :
    ∀ x ∈ (T.part ε).toSubmodule, ρ r x ∈ (T.part (-ε)).toSubmodule := by
  intro x hx
  rw [part, End.mem_eigenspace_iff] at hx
  change ρ r x ∈ T.op.eigenspace (-ε)
  rw [End.mem_eigenspace_iff, T.twist, R.sign, signValue_neg, neg_one_smul, hx, map_smul, neg_smul]

theorem nonzero [Nontrivial V] (R : Reflection χ r) {ε : ℂ} (he : ε * ε = 1) :
    T.part ε ≠ ⊥ := by
  have h : Function.Involutive (ρ r) := R.twice ρ
  have ant : T.op * ρ r = -(ρ r * T.op) := by
    ext x
    simp only [End.mul_apply, T.twist, R.sign, signValue_neg, neg_one_smul, LinearMap.neg_apply]
  have hn := nontrivial_eigenspace_of_anticommute T.op T.square ε he (ρ r) h.bijective ant
  exact fun eq ↦ (Submodule.nontrivial_iff_ne_bot.mp hn)
    (congrArg Subrepresentation.toSubmodule eq)

/-- Both orientation spaces are nonzero before irreducibility is used. -/
theorem restriction [Nontrivial V] [IsIrreducible ρ]
    (R : Reflection χ r) (hadm : Reflection.FiniteType ρ) :
    IsCompl (T.part 1).toSubmodule (T.part (-1)).toSubmodule ∧
    IsIrreducible (T.part 1).toRepresentation ∧ IsIrreducible (T.part (-1)).toRepresentation ∧
    (∀ f : (T.part 1).toRepresentation.IntertwiningMap (T.part (-1)).toRepresentation, f = 0) ∧
    (∀ f : (T.part (-1)).toRepresentation.IntertwiningMap (T.part 1).toRepresentation, f = 0) := by
  exact R.splitting hadm (T.nonzero R (by simp)) (T.nonzero R (by simp))
    (Submodule.disjoint_def.mpr (by
      intro x hx hy
      have eq : ((1 : ℂ) - -1) • x = 0 := by
        rw [sub_smul, ← End.mem_eigenspace_iff.mp (show x ∈ T.op.eigenspace 1 from hx),
          ← End.mem_eigenspace_iff.mp (show x ∈ T.op.eigenspace (-1) from hy), sub_self]
      exact (smul_eq_zero.mp eq).resolve_left (by norm_num)))
    (T.swap R 1) (by simpa only [neg_neg] using T.swap R (-1))

/-- Equivariant inclusion of an invariant space of sections stable
under the orientation involution. -/
def restrict (U : Subrepresentation ρ)
    (h : ∀ x ∈ U.toSubmodule, T.op x ∈ U.toSubmodule) :
    Orientation χ U.toRepresentation where
  op := T.op.restrict h
  square := by
    ext x
    exact LinearMap.congr_fun T.square x.val
  twist g x := Subtype.ext (T.twist g x.val)

variable (j : P →* G) (σ : Representation ℂ P Y)
    (A : Orientation (χ.comp j) σ)

/-- On the full space of equivariant sections the orientation is
f(g) ↦ χ(g) A f(g). This uses the genuine inducing representation
itself, so a common modulus character has no effect. -/
def onSections : Orientation χ (coind j σ) where
  op :=
    { toFun f := ⟨fun g ↦ signValue (χ g) • A.op (f.val g), by
        intro p g
        dsimp only
        rw [f.property p g, A.twist, map_mul, signValue_mul, MonoidHom.comp_apply,
          map_smul, smul_smul, mul_comm (signValue (χ (j p))), mul_assoc, signValue_square, mul_one]⟩
      map_add' f f' := by ext; simp [map_add, smul_add]
      map_smul' c f := by ext; simp [smul_comm (signValue _) c] }
  square := by
    ext f g
    change signValue (χ g) • A.op (signValue (χ g) • A.op (f.val g)) = f.val g
    rw [map_smul, smul_smul, signValue_square, one_smul]
    exact LinearMap.congr_fun A.square _
  twist h f := by
    ext g
    change signValue (χ g) • A.op (f.val (g * h)) =
      signValue (χ h) • signValue (χ (g * h)) • A.op (f.val (g * h))
    rw [map_mul, signValue_mul, smul_smul, mul_comm (signValue (χ g)), ← mul_assoc,
      signValue_square, one_mul]

/-- Evaluation on the positive component identifies the sign of the
induced section. The parabolic must meet the negative component. -/
theorem onSections_iff (p : P) (hp : χ (j p) = -1) (ε : ℂ) (f : coindV j σ) :
    f ∈ ((onSections j σ A).part ε).toSubmodule ↔
      ∀ g : χ.ker, f.val g ∈ A.op.eigenspace ε := by
  change f ∈ (onSections j σ A).op.eigenspace ε ↔ _
  rw [End.mem_eigenspace_iff]
  constructor
  · intro he g
    have eq : signValue (χ g.val) • A.op (f.val g) = ε • f.val g :=
      congrArg (fun t : coindV j σ ↦ t.val g) he
    rw [show χ g.val = 1 from g.property, signValue_one, one_smul] at eq
    exact End.mem_eigenspace_iff.mpr eq
  intro h
  have hx (g : G) (hg : χ g = 1) : A.op (f.val g) = ε • f.val g :=
    End.mem_eigenspace_iff.mp (h ⟨g, hg⟩)
  ext g
  change signValue (χ g) • A.op (f.val g) = ε • f.val g
  rcases Int.units_eq_one_or (χ g) with hg | hg
  · rw [hg, signValue_one, one_smul, hx g hg]
  have hn : χ (j p⁻¹ * g) = 1 := by
    rw [map_mul, map_inv, map_inv, hp, hg, inv_mul_cancel]
  have eq := f.property p (j p⁻¹ * g)
  rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul] at eq
  rw [eq, A.twist, MonoidHom.comp_apply, hp, hg, hx _ hn, map_smul, smul_smul,
    signValue_square, one_smul]

end Orientation
end ClassicalFPP.SectionSeven
