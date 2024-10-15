import Lean
import LeanLambda.Lib
open Lean

inductive Λ where
  | v   : String → Λ
  | app : Λ → Λ → Λ
  | lam : String → Λ → Λ

namespace Λ

scoped infixl:128 " @@ " => Λ.app

def size : Λ → Nat
| .v _ => 1
| .app M N => size M + size N
| .lam _ M => size M + 1

def struct : Λ → Tree
| .v _ => .leaf
| .app M N => .node [struct M, struct N]
| .lam _ M => .node [struct M]

def structEq (M N : Λ) : Prop := struct M = struct N

scoped infix:50 " =ₛ " => structEq

def fvar : Λ → List String
| .v a => [a]
| .app a b => fvar a ++ fvar b
| .lam a b => List.filter (fun x => x ≠ a) (fvar b)

def bvar : Λ → List String
| .v _ => []
| .app a b => bvar a ++ bvar b
| .lam a b => a :: bvar b

def avar (l : Λ) := fvar l ++ bvar l

section FVarBVar

  theorem size_pos {M} : size M > 0 := by
    induction M
    case v => simp [size]
    case app M N _ IHN => rw [size]; apply Nat.le_trans IHN (Nat.le_add_left _ _)
    case lam z _ => simp [size]

  theorem size_app_lt_left {M N} : size M < size (M @@ N) := by
    rw [size]; exact Nat.add_lt_add_left (n:=0) size_pos _

  theorem size_app_lt_right {M N} : size N < size (M @@ N) := by
    rw [size, Nat.add_comm]; exact Nat.add_lt_add_left (n:=0) size_pos _

  theorem size_lam_lt {M z} : size M < size (.lam z M) := by
    rw [size]; exact Nat.le_refl _

  theorem structEq_eq {M N} : (M =ₛ N) = (struct M = struct N) := rfl

  theorem structEq_refl {M} : M =ₛ M := rfl

  theorem structEq_symm {M N} : M =ₛ N → N =ₛ M := Eq.symm

  theorem structEq_symm' {M N} : M =ₛ N ↔ N =ₛ M := Iff.intro Eq.symm Eq.symm

  theorem structEq_trans {M N P} : M =ₛ N → N =ₛ P → structEq M P := Eq.trans

  theorem structEq_var_True {x y} : .v x =ₛ .v y := rfl

  theorem structEq_app_iff {M₁ N₁ M₂ N₂} : M₁ @@ N₁ =ₛ M₂ @@ N₂ ↔ M₁ =ₛ M₂ ∧ N₁ =ₛ N₂ := by
    simp [structEq, struct]

  theorem structEq_lam_iff {M N x y} : .lam x M =ₛ .lam y N ↔ M =ₛ N := by
    simp [structEq, struct]

  theorem structEq_var_left {M x} : (.v x) =ₛ M → ∃ y, M = .v y := by
    rw [structEq]; cases M <;> simp [struct]

  theorem structEq_var_right {M x} : M =ₛ (.v x) → ∃ y, M = .v y := by
    rw [structEq]; cases M <;> simp [struct]

  theorem structEq_app_left {M N P} : (M @@ N) =ₛ P → ∃ M' N', P = M' @@ N' ∧ M =ₛ M' ∧ N =ₛ N' := by
    cases P <;> intro h <;> try (simp [structEq, struct] at h; done)
    case app M' N' => exists M', N'; simp_all [structEq, struct]

  theorem structEq_app_right {M N P} : P =ₛ (M @@ N) → ∃ M' N', P = M' @@ N' ∧ M =ₛ M' ∧ N =ₛ N' := by
    cases P <;> intro h <;> try (simp [structEq, struct] at h; done)
    case app M' N' => exists M', N'; simp_all [structEq, struct]

  theorem structEq_lam_left {M N z} : .lam z M =ₛ N → ∃ M' z', N = .lam z' M' ∧ M =ₛ M' := by
    cases N <;> intro h <;> try (simp [structEq, struct] at h; done)
    case lam z' M' => exists M', z'; simp_all [structEq, struct]

  theorem structEq_lam_right {M N z} : N =ₛ .lam z M → ∃ M' z', N = .lam z' M' ∧ M =ₛ M' := by
    cases N <;> intro h <;> try (simp [structEq, struct] at h; done)
    case lam z' M' => exists M', z'; simp_all [structEq, struct]

  theorem mem_fvar_var_iff {x y} : (y ∈ fvar (.v x)) ↔ (y = x) := by
    rw [fvar]; simp

  theorem mem_fvar_app_iff {M N x} : (x ∈ fvar (M @@ N)) ↔ (x ∈ fvar M ∨ x ∈ fvar N) := by
    rw [fvar, List.mem_append]

  theorem mem_fvar_lam_iff {x M y} : (y ∈ fvar (.lam x M)) ↔ (y ∈ fvar M ∧ y ≠ x) := by
    rw [fvar, List.mem_filter]; simp

  theorem notin_fvar_lam_iff {x : String} {M : Λ} {y : String} : y ∉ (lam x M).fvar ↔ y ∉ M.fvar ∨ y = x := by
    rw [mem_fvar_lam_iff]; rw [Classical.not_and_iff_or_not_not, Classical.not_not]

  theorem mem_bvar_var_iff {x y} : (y ∈ bvar (.v x)) ↔ False := by
    rw [bvar]; simp

  theorem mem_bvar_app_iff {M N x} : (x ∈ bvar (M @@ N)) ↔ (x ∈ bvar M ∨ x ∈ bvar N) := by
    rw [bvar, List.mem_append]

  theorem mem_bvar_lam_iff {x M y} : (y ∈ bvar (.lam x M)) ↔ (y ∈ bvar M ∨ y = x) := by
    rw [bvar, List.mem_cons]; simp [or_comm]

  theorem mem_avar {M x} : (x ∈ avar M) ↔ (x ∈ fvar M ∨ x ∈ bvar M) := by
    rw [avar, List.mem_append]

  theorem notin_avar {M x} : (x ∉ avar M) ↔ (x ∉ fvar M ∧ x ∉ bvar M) := by simp [mem_avar]

  theorem notin_avar_notin_fvar {M x} : x ∉ avar M → x ∉ fvar M := by
    rw [notin_avar]; intro h; simp [h]

  theorem notin_avar_notin_bvar {M x} : x ∉ avar M → x ∉ bvar M := by
    rw [notin_avar]; intro h; simp [h]

  theorem mem_avar_var_iff {x y} : (y ∈ avar (.v x)) ↔ (y = x) := by
    rw [mem_avar, mem_fvar_var_iff, mem_bvar_var_iff]; simp

  theorem mem_avar_app_iff {M N x} : (x ∈ avar (M @@ N)) ↔ (x ∈ avar M ∨ x ∈ avar N) := by
    simp only [mem_avar, mem_fvar_app_iff, mem_bvar_app_iff]
    rw [iff_iff_eq]; ac_rfl

  theorem mem_avar_lam_iff {x M y} : (y ∈ avar (.lam x M)) ↔ (y ∈ avar M ∨ y = x) := by
    simp only [mem_avar, mem_fvar_lam_iff, mem_bvar_lam_iff]
    cases (decEq y x) <;> simp [*]

end FVarBVar


inductive Rename (x y : String) : Λ → Λ → Prop where
  | v₁   : Rename x y (.v x) (.v y)
  | v₂   : ∀ {z}, z ≠ x → z ≠ y → Rename x y (.v z) (.v z)
  | app  : ∀ {M M' N N'}, Rename x y M M' → Rename x y N N' → Rename x y (M @@ N) (M' @@ N')
  | lam₁ : ∀ {N}, (y ∉ fvar N) ∨ y = x → Rename x y (.lam x N) (.lam x N)
  | lam₂ : ∀ {N N'} {z}, z ≠ x → z ≠ y → Rename x y N N' → Rename x y (.lam z N) (.lam z N')

def rename (x y : String) : Λ → Λ
| .v z => if z = x then .v y else .v z
| .app M N => rename x y M @@ rename x y N
| .lam z M => if z = x then .lam z M else .lam z (rename x y M)

section Rename

  scoped syntax:100 term " -[ " term " ⇒ " term " ]- " term : term
  macro_rules
   | `(term | $M -[ $x ⇒ $y ]- $N) => `(Rename $x $y $M $N)

  theorem Rename_eq_rename {M N x y} : (M -[ x ⇒ y ]- N) → N = rename x y M := by
    induction M generalizing N x y
    case v z =>
      intro h <;> cases h
      case v₁ => simp [rename]
      case v₂ => simp [rename, *]
    case app P Q IHP IHQ =>
      intro h <;> cases h
      case app P' Q' HP' HQ' => rw [rename, IHP HP', IHQ HQ']
    case lam z M IHM =>
      intro h <;> cases h
      case lam₁ hv => simp [rename]
      case lam₂ P hnezx hnezy HP => simp [rename, hnezx, ← IHM HP]

  theorem rename_size_eq {M x y} : size (rename x y M) = size M := by
    induction M <;> simp only [rename, size]
    case v z => cases Classical.em (z = x) <;> simp [*, size]
    case app M N IHM IHN => rw [IHM, IHN]
    case lam z M IHM => cases Classical.em (z = x) <;> simp [*, size]

  theorem Rename_size_eq {M N x y} : (M -[ x ⇒ y ]- N) → size M = size N := by
    induction M generalizing N <;> intro hr
    case v z => cases hr <;> rfl
    case app M₁ M₂ IHM₁ IHM₂ =>
      cases hr
      case app N₁ N₂ HN₁ HN₂ => simp [size, IHM₁ HN₁, IHM₂ HN₂]
    case lam z M IHM =>
      cases hr
      case lam₁ hv => rfl
      case lam₂ N hnezx hnezy hr => simp [size, IHM hr]

  theorem rename_structEq {M x y} : M =ₛ rename x y M := by
    rw [structEq]; induction M
    case v z => cases Classical.em (z = x) <;> simp [struct, rename, *]
    case app M N IHM IHN => simp only [struct, rename, ← IHM, ← IHN]
    case lam z M IHM =>
      rw [rename, Logic.ite_map (f:=struct)]
      simp only [struct, ← IHM, ite_id]

  theorem Rename_structEq {M N x y} : (M -[ x ⇒ y ]- N) → M =ₛ N := by
    intro h; rw [Rename_eq_rename h]; exact rename_structEq

  theorem Rename_refl {M x} : M -[ x ⇒ x ]- M := by
    induction M
    case v y =>
      cases Classical.em (y = x)
      case inl h => rw [h]; exact .v₁
      case inr h => apply Rename.v₂ <;> assumption
    case app M N IHM IHN =>
      exact .app IHM IHN
    case lam y M IHM =>
      cases Classical.em (y = x)
      case inl h => rw [h]; apply Rename.lam₁ <;> simp
      case inr h => apply Rename.lam₂ <;> assumption

  theorem rename_refl {M x} : rename x x M = M := by
    apply Eq.symm; apply Rename_eq_rename Rename_refl

  theorem Rename_unique {M N₁ N₂ x y} : (M -[x ⇒ y]- N₁) → (M -[x ⇒ y]- N₂) → N₁ = N₂ := by
    intro h₁ h₂; rw [Rename_eq_rename h₁, Rename_eq_rename h₂]

  theorem Rename_same_implies_eq {M N x} : (M -[x ⇒ x]- N) → M = N := by
    intro h; apply Rename_unique Rename_refl h

  theorem rename_nofree_same {M x y} : x ∉ fvar M → rename x y M = M := by
    induction M generalizing x y <;> intro hx <;> rw [rename]
    case v z =>
      rw [mem_fvar_var_iff] at hx; simp [Ne.symm hx]
    case app M₁ M₂ IHM₁ IHM₂ =>
      rw [mem_fvar_app_iff, not_or] at hx
      rw [IHM₁ hx.left, IHM₂ hx.right]
    case lam z M IHM =>
      rw [notin_fvar_lam_iff] at hx
      cases hx
      case inl hx => rw [IHM hx]; cases Classical.em (z = x) <;> simp [*]
      case inr heqxz => simp [heqxz]

  theorem Rename_nofree_same {M N x y} : (M -[x ⇒ y]- N) → (x ∉ fvar M) → M = N := by
    intro hx hMN; rw [Rename_eq_rename hx]; apply Eq.symm; apply rename_nofree_same hMN

  theorem rename_idem_α {M x y z} : x ≠ y → rename x z (rename x y M) = rename x y M := by
    induction M <;> intro hnexy
    case v w => cases Classical.em (w = x) <;> simp [rename, Ne.symm hnexy, *]
    case app M N IHM IHN =>
      simp only [rename, fvar]; rw [IHM hnexy, IHN hnexy]
    case lam w M IHM =>
      cases Classical.em (w = x)
      case inl h => simp [rename, h]
      case inr h => simp [rename, h, IHM hnexy]

  theorem rename_idem_β {M x y z} : rename x z (rename y z M) = rename y z (rename x z M) := by
    induction M
    case v w =>
      cases Classical.em (w = x)
      case inl heqwx =>
        cases heqwx
        cases Classical.em (x = y) <;> simp [rename, *]
      case inr hnewx =>
        cases Classical.em (w = y)
        case inl heqwy => cases heqwy; simp [rename, *]
        case inr hnexy => simp [rename, *]
    case app M N IHM IHN =>
      simp only [rename, fvar]; rw [IHM, IHN]
    case lam w M IHM =>
      cases Classical.em (w = x)
      case inl heqwx =>
        cases heqwx; cases Classical.em (x = y) <;> simp [rename, *]
      case inr hnewx =>
        cases Classical.em (w = y)
        case inl heqwy => cases heqwy; simp [rename, *]
        case inr hnewy => simp [rename, *]

  theorem rename_idem' {M x y} : rename x y (rename x y M) = rename x y M := by
    cases Classical.em (x = y)
    case inl heqxy => simp [heqxy, rename_refl]
    case inr hnexy => simp [rename_idem_α hnexy]

  theorem rename_fvar_upper {M x y z} : z ∈ fvar (rename x y M) → (z ∈ fvar M ∧ z ≠ x) ∨ z = y := by
    induction M generalizing x y z <;> intro hz
    case v w =>
      rw [rename] at hz; rw [fvar, List.mem_singleton]
      cases Classical.em (w = x) <;> simp_all [fvar]
    case app M N IHM IHN =>
      rw [mem_fvar_app_iff, or_and_right, or_or_distrib_right]
      rw [rename, mem_fvar_app_iff] at hz; cases hz
      case inl hz => exact Or.inl (IHM hz)
      case inr hz => exact Or.inr (IHN hz)
    case lam w M IHM =>
      rw [rename] at hz; rw [mem_fvar_lam_iff]
      cases Classical.em (w = x)
      case inl heqwx => cases heqwx; simp only [if_true, mem_fvar_lam_iff] at hz; simp [hz]
      case inr hnewx =>
        simp only [hnewx, if_false, mem_fvar_lam_iff] at hz
        have hz' := IHM hz.left
        cases hz'
        case inl hz' => simp [hz', hz]
        case inr hz' => cases hz'; simp

  theorem rename_fvar_lower₁ {M x y} : ∀ {z}, z ≠ x ∧ z ∈ fvar M → z ∈ fvar (rename x y M) := by
    induction M <;> intro z hz
    case v w =>
      cases Classical.em (w = x)
      case inl heqwx => cases heqwx; simp [fvar] at hz
      case inr hnewx => rw [mem_fvar_var_iff] at hz; cases hz.right; simp [rename, hz.left, fvar]
    case app M N IHM IHN =>
      rw [rename, mem_fvar_app_iff]; rw [mem_fvar_app_iff, and_or_left] at hz
      cases hz
      case inl hz => exact Or.inl (IHM hz)
      case inr hz => exact Or.inr (IHN hz)
    case lam w M IHM =>
      rw [mem_fvar_lam_iff] at hz; rw [rename]
      cases Classical.em (w = x)
      case inl heqwx => cases heqwx; simp only [if_true]; rw [mem_fvar_lam_iff]; simp [hz]
      case inr hnewx => simp only [hnewx, if_false]; rw [mem_fvar_lam_iff]; exact And.intro (IHM ⟨hz.left, hz.right.left⟩) (hz.right.right)

  theorem Rename_fvar {M N x y} : (M -[ x ⇒ y ]- N) →
    (x ∈ fvar M → (∀ z, (z ∈ fvar N) ↔ ((z ∈ fvar M ∧ z ≠ x) ∨ z = y))) ∧
    (x ∉ fvar M → (∀ z, (z ∈ fvar N) ↔ (z ∈ fvar M))) := by
    induction M generalizing x y N <;> intro hv
    case v z =>
      cases hv <;> simp only [mem_fvar_var_iff] <;> apply And.intro <;> intros <;> simp_all
    case app P Q IHP IHQ =>
      cases hv; case app P' Q' HP HQ =>
        simp only [mem_fvar_app_iff] at *; apply And.intro <;> intro hx z
        case left =>
          cases hx
          case inl hxP =>
            rw [(IHP HP).left hxP]
            cases Classical.em (x ∈ Q.fvar)
            case inl hxQ =>
              rw [(IHQ HQ).left hxQ]
              rw [← or_or_distrib_right, ← or_and_right]
            case inr hxQ =>
              rw [(IHQ HQ).right hxQ]
              suffices s₁ : (z ∈ P.fvar ∧ z ≠ x ∨ z ∈ Q.fvar) ↔ ((z ∈ P.fvar ∨ z ∈ Q.fvar) ∧ z ≠ x) by
                conv => enter [1]; rw [or_assoc]; enter [2]; rw [or_comm]
                conv => enter [1]; rw [← or_assoc]
                rw [Logic.or_iff_or_iff_not_imp_right]; intro _; assumption
              suffices s₂ : (z ∈ Q.fvar) ↔ (z ∈ Q.fvar ∧ z ≠ x) by
                conv => enter [2]; rw [or_and_right]
                rw [Logic.or_iff_or_iff_not_imp_left]; intro _; assumption
              apply Iff.symm; rw [and_iff_left_iff_imp]
              exact fun hzQ heq => hxQ (heq ▸ hzQ)
          case inr hxQ =>
            rw [(IHQ HQ).left hxQ]
            cases Classical.em (x ∈ P.fvar)
            case inl hxP =>
              rw [(IHP HP).left hxP]
              rw [← or_or_distrib_right, ← or_and_right]
            case inr hxP =>
              rw [(IHP HP).right hxP]
              suffices s₁ : (z ∈ P.fvar ∨ z ∈ Q.fvar ∧ z ≠ x) ↔ ((z ∈ P.fvar ∨ z ∈ Q.fvar) ∧ z ≠ x) by
                conv => enter [1]; rw [← or_assoc]
                rw [Logic.or_iff_or_iff_not_imp_right]; intro _; exact s₁
              suffices s₂ : (z ∈ P.fvar) ↔ (z ∈ P.fvar ∧ z ≠ x) by
                conv => enter [2]; rw [or_and_right]
                rw [Logic.or_iff_or_iff_not_imp_right]; intro _; exact s₂
              apply Iff.symm; rw [and_iff_left_iff_imp]
              exact fun hzP heq => hxP (heq ▸ hzP)
        case right =>
          rw [not_or] at hx
          rw [(IHP HP).right hx.left, (IHQ HQ).right hx.right]
    case lam z M IHM =>
      cases hv <;> simp only [mem_fvar_lam_iff]
      case lam₁ hf => simp
      case lam₂ N hnex hney IH =>
        apply And.intro <;> intro hf w
        case left =>
          rw [(IHM IH).left hf.left]
          suffices s : w = y ∧ w ≠ z ↔ w = y by
            conv => enter [1]; rw [or_and_right]
            conv => enter [1, 1]; rw [Logic.and_2_3_right]
            rw [Logic.or_iff_or_iff_not_imp_left]; intro _; exact s
          rw [and_iff_left_iff_imp]; intro heq; rw [heq]; apply Ne.symm hney
        case right =>
          rw [Classical.not_and_iff_or_not_not, Classical.not_not] at hf
          cases Classical.em (x ∈ M.fvar)
          case inl hxM =>
            rw [(IHM IH).left hxM]
            have heqxz : x = z := by
              cases hf
              case inl hnxM => exfalso; exact (hnxM hxM)
              case inr heq => exact heq
            rw [heqxz] at hnex; contradiction
          case inr hxM =>
            rw [(IHM IH).right hxM]

  theorem Rename_fvar_in {M N x y} : (M -[ x ⇒ y ]- N) → x ∈ fvar M →
    (∀ z, (z ∈ fvar N) ↔ ((z ∈ fvar M ∧ z ≠ x) ∨ z = y)) :=
    fun hr => (Rename_fvar hr).left

  theorem Rename_fvar_notin {M N x y} : (M -[ x ⇒ y ]- N) → x ∉ fvar M →
    (∀ z, (z ∈ fvar N) ↔ (z ∈ fvar M)) :=
    fun hr => (Rename_fvar hr).right

  theorem Rename_fvar_upper {M N x y z} : (M -[ x ⇒ y ]- N) → z ∈ fvar N → (z ∈ fvar M ∧ z ≠ x) ∨ z = y := by
    intro hr hz; rw [Rename_eq_rename hr] at hz; exact rename_fvar_upper hz

  theorem Rename_fvar_neq_in {M N x y} : (M -[ x ⇒ y ]- N) → ∀ z, z ≠ x → z ∈ fvar M → z ∈ fvar N := by
    intro hr z hnezx hzM
    cases Classical.em (x ∈ fvar M)
    case inl hx => rw [Rename_fvar_in hr hx]; simp [*]
    case inr hx => rw [Rename_fvar_notin hr hx]; exact hzM

  theorem rename_fvar_neq_notin_then_notin {M x y z} : z ≠ y → z ∉ fvar M → z ∉ fvar (rename x y M) := by
    intro hnezy hz h; have h' := rename_fvar_upper h; simp [hz, hnezy] at h'

  theorem Rename_fvar_neq_notin_then_notin {M N x y z} : (M -[ x ⇒ y ]- N) → z ≠ y → z ∉ fvar M → z ∉ fvar N := by
    intro hr hnezy h; rw [Rename_eq_rename hr]; apply rename_fvar_neq_notin_then_notin <;> assumption

  theorem rename_fvar_neq_notin {M x y} : x ≠ y → x ∉ fvar (rename x y M) := by
    intro hnexy hx; have hx' := rename_fvar_upper hx; simp [hnexy] at hx'

  theorem Rename_fvar_neq_notin {M N x y} : (M -[ x ⇒ y ]- N) → x ≠ y → x ∉ fvar N := by
    intro hr hnexy; rw [Rename_eq_rename hr]; exact rename_fvar_neq_notin hnexy

  theorem rename_bvar {M x y} : bvar (rename x y M) = bvar M := by
    induction M generalizing x y
    case v z => cases Classical.em (z = x) <;> simp [rename, bvar, *]
    case app M P IHM IHP => rw [rename, bvar, bvar, IHM, IHP]
    case lam z M IHM => cases Classical.em (z = x) <;> simp [rename, bvar, *]

  theorem Rename_bvar {M N x y} : (M -[ x ⇒ y ]- N) → bvar M = bvar N := by
    intro h; rw [Rename_eq_rename h]; apply Eq.symm; apply rename_bvar

  theorem rename_avar_neq_notin_then_notin {M x y z} : z ≠ y → z ∉ avar M → z ∉ avar (rename x y M) := by
    intro hnezy hz; rw [notin_avar] at hz
    rw [notin_avar, rename_bvar]; apply And.intro (rename_fvar_neq_notin_then_notin hnezy hz.left) hz.right

  theorem Rename_avar_neq_notin_then_notin {M N x y z} : (M -[ x ⇒ y ]- N) → z ≠ y → z ∉ avar M → z ∉ avar N := by
    intro hr hnezy h; rw [Rename_eq_rename hr]; apply rename_avar_neq_notin_then_notin <;> assumption

  theorem Rename_implies_rename {M N x y} : (M -[ x ⇒ y ]- N) → (M -[ x ⇒ y ]- rename x y M) := by
    intro h; rw [← Rename_eq_rename h]; assumption

  theorem Rename_rename_if_noall {M x y} : y ∉ avar M ∨ y = x → (M -[ x ⇒ y ]- (rename x y M)) := by
    induction M generalizing x y
    case v z =>
      intro h <;> cases h
      case inl h =>
        rw [mem_avar_var_iff] at h; rw [rename]; cases Classical.em (z = x)
        case inl heqzx => cases heqzx; simp only [if_true]; exact .v₁
        case inr hnezx => simp only [hnezx, if_false]; exact .v₂ hnezx (Ne.symm h)
      case inr h =>
        rw [rename, h]; cases Classical.em (z = x)
        case inl heqzx => simp only [heqzx, if_true]; constructor
        case inr hnezx => simp only [hnezx, if_false]; exact .v₂ hnezx hnezx
    case app M N IHM IHN =>
      rw [rename]; intro h
      rw [mem_avar_app_iff, not_or, and_or_right] at h
      apply Rename.app (IHM h.left) (IHN h.right)
    case lam z M IHM =>
      intro h; rw [mem_avar_lam_iff, not_or, and_or_right] at h
      rw [rename]
      cases Classical.em (z = x)
      case inl heqzx =>
        cases heqzx; simp only [if_true]; apply Rename.lam₁
        apply Logic.or_imp_or_iff_imp_right.mpr _ h.left
        intro ⟨_, h'⟩; rw [mem_avar, not_or] at h'; exact h'.left
      case inr hnezx =>
        have nezy : z ≠ y := by intro eqzy; rw [eqzy] at h hnezx; simp [hnezx] at h hnezx
        simp only [hnezx, if_false]; apply Rename.lam₂ hnezx nezy (IHM h.left)

  theorem Rename_exists_if_noall {M x y} : y ∉ avar M ∨ y = x → ∃ N, M -[ x ⇒ y ]- N := by
    intro hy; exists (rename x y M); exact Rename_rename_if_noall hy

  theorem Rename_exists_then_nofree {M N x y} : (M -[ x ⇒ y ]- N) → y ∉ fvar M ∨ y = x := by
    induction M generalizing N x y
    case v z =>
      intro h; rw [mem_fvar_var_iff]; cases h
      case v₁ => apply Logic.em'
      case v₂ hnezx hnezy => apply Or.inl; apply Ne.symm hnezy
    case app M P IHM IHP =>
      intro h; cases h
      case app M' P' HM' HP' =>
        rw [mem_fvar_app_iff, not_or, and_or_right]
        apply And.intro (IHM HM') (IHP HP')
    case lam z M IHM =>
      intro h; rw [notin_fvar_lam_iff]
      cases h
      case lam₁ hv => apply Or.inl hv
      case lam₂ N hnezx hnezy hr => rw [Logic.or_2_3_right]; apply Or.inl (IHM hr)

  theorem rename_implies_Rename_if_noall {M N x y} : y ∉ avar M ∨ y = x → N = rename x y M → (M -[ x ⇒ y ]- N) := by
    intro hy hr; rw [hr]; exact Rename_rename_if_noall hy

  theorem Rename_trans {M N P x y z} : (M -[ x ⇒ y ]- N) → (N -[ y ⇒ z ]- P) → (M -[ x ⇒ z ]- P) := by
    induction M generalizing N P x y z <;> intro hM hN
    case v w =>
      cases hM
      case v₁ =>
        cases hN <;> try contradiction
        exact Rename.v₁
      case v₂ =>
        cases hN <;> try contradiction
        apply Rename.v₂ <;> assumption
    case app M₁ M₂ IHM₁ IHM₂ =>
      cases hM
      case app N₁ N₂ HN₁ HN₂ =>
        cases hN
        case app P₁ P₂ HP₁ HP₂ =>
          exact Rename.app (IHM₁ HN₁ HP₁) (IHM₂ HN₂ HP₂)
    case lam w M IHM =>
      cases hM
      case lam₁ hw =>
        cases hN
        case lam₁ hz => exact Rename.lam₁ hz
        case lam₂ N hnewy hnewz hr =>
          have hy : y ∉ M.fvar := Or.resolve_right hw (Ne.symm hnewy)
          have heqMN : M = N := Rename_nofree_same hr hy
          have hz₁ : z ∉ fvar M ∨ z = y := Rename_exists_then_nofree hr
          have hz : ¬z ∈ fvar N ∨ z = w := by
            rw [Rename_fvar_notin hr hy]
            cases hz₁
            case inl h => exact Or.inl h
            case inr h => rw [h]; exact hw
          rw [heqMN]; exact Rename.lam₁ hz
      case lam₂ N hnewx hnewy hr₁ =>
        cases hN
        case lam₁ hz => contradiction
        case lam₂ P hnezy hnewz hr₂ => apply Rename.lam₂ hnewx hnewz (IHM hr₁ hr₂)

  theorem rename_trans {M N P x y z} : (M -[ x ⇒ y ]- N) → (N -[ y ⇒ z ]- P) → rename y z (rename x y M) = rename x z M := by
    intro hxy hyz; rw [← Rename_eq_rename hxy, ← Rename_eq_rename hyz, ← Rename_eq_rename (Rename_trans hxy hyz)]

  theorem Rename_rename_revert {M N x y} : (M -[ x ⇒ y ]- N) → M = rename y x N := by
    induction M generalizing N x y <;> intro hN
    case v w => cases hN <;> simp only [rename, *, if_true, if_false]
    case app M P IHM IHP =>
      cases hN
      case app M' P' hM' hP' => rw [rename, IHM hM', IHP hP']
    case lam z M IHM =>
      cases hN
      case lam₁ hy =>
        rw [rename]
        cases Classical.em (y = z)
        case inl heqyz => cases heqyz; simp
        case inr hneyz =>
          have hny : y ∉ fvar M := Or.resolve_right hy hneyz
          rw [rename_nofree_same hny]; simp [*]
      case lam₂ P hnezx hnezy hr =>
        simp [rename, hnezy, ← IHM hr]

  theorem Rename_revert {M N P x y} : (M -[ x ⇒ y ]- N) → (N -[ y ⇒ x ]- P) → M = P := by
    intro hMN hNP
    have hMP : (M -[ x ⇒ x ]- P) := Rename_trans hMN hNP
    exact Rename_same_implies_eq hMP

  theorem Rename_square_forward {M N M' N' x y z w} : x ≠ z → y ≠ z → x ≠ w → y ≠ w →
    (M -[ x ⇒ y ]- N) → (M -[z ⇒ w]- M') → (N -[z ⇒ w]- N') → (M' -[ x ⇒ y ]- N') := by
    induction M generalizing N M' N' x y z w <;> intro hnexz hneyz hnexw hneyw rN rM' rN'
    case v t =>
      cases rN
      case v₁ =>
        cases rM'
        case v₁ => contradiction
        case v₂ hnetz hnetw =>
          cases rN'
          case v₁ => contradiction
          case v₂ => exact Rename.v₁
      case v₂ hnetx hnety =>
        cases rM'
        case v₁ =>
          cases rN'
          case v₁ => exact Rename.v₂ (Ne.symm hnexw) (Ne.symm hneyw)
          case v₂ => contradiction
        case v₂ hnetz hnetw =>
          cases rN'
          case v₁ => contradiction
          case v₂ => exact Rename.v₂ hnetx hnety
    case app M₁ M₂ IHM₁ IHM₂ =>
      cases rN
      case app N₁ N₂ hM₁ hM₂ =>
        cases rM'
        case app M'₁ M'₂ hM'₁ hM'₂ =>
          cases rN'
          case app N'₁ N'₂ hN'₁ hN'₂ =>
            apply Rename.app ?M₁N₁ ?M₂N₂
            case M₁N₁ => apply IHM₁ hnexz hneyz hnexw hneyw <;> assumption
            case M₂N₂ => apply IHM₂ hnexz hneyz hnexw hneyw <;> assumption
    case lam t M IHM =>
      cases rN
      case lam₁ hy =>
        have heqM'N' : M' = N' := Rename_unique rM' rN'; rw [← heqM'N']
        cases rM'
        case lam₁ => contradiction
        case lam₂ M' hnetz hnetw rM =>
          have hy' : ¬y ∈ M'.fvar ∨ y = t := by
            cases hy;
            case inl hy =>
              apply Or.inl; apply Rename_fvar_neq_notin_then_notin rM hneyw hy
            case inr => simp [*]
          exact Rename.lam₁ hy'
      case lam₂ N hnetx hnety hr =>
        cases rM'
        case lam₁ hw =>
          cases rN'
          case lam₁ hw' => exact Rename.lam₂ hnetx hnety hr
          case lam₂ => contradiction
        case lam₂ M' hnetz hnetw rM =>
          cases rN'
          case lam₁ => contradiction
          case lam₂ N' _ _ rN =>
            have IHM' := IHM hnexz hneyz hnexw hneyw hr rM rN
            exact Rename.lam₂ hnetx hnety IHM'

end Rename


/-- `noUnder x y M` <-> `no x under λy in M` -/
def noUnder (x y : String) : Λ → Bool
| .v _ => true
| .app M N => noUnder x y M && noUnder x y N
| .lam z M => if z = y then x ∉ avar M else noUnder x y M

/-- `noFUnder x y M` <-> `no free occurrences of x in M appear under λy` -/
def noFUnder (x y : String) : Λ → Bool
| .v _ => true
| .app M N => noFUnder x y M && noFUnder x y N
| .lam z M => (z = x) || (if z = y then x ∉ fvar M else noFUnder x y M)

section NoUnder

  theorem noall_implies_noUnder {M x y} : x ∉ avar M → noUnder x y M := by
    induction M <;> intro hx
    case v z => rfl
    case app M N IHM IHN =>
      rw [noUnder]; rw [mem_avar_app_iff, not_or] at hx
      rw [IHM hx.left, IHN hx.right]; rfl
    case lam z M IHM =>
      rw [mem_avar_lam_iff, not_or] at hx
      cases Classical.em (x = z)
      case inl heqxz => simp [heqxz] at hx
      case inr hnexz =>
        simp only [hnexz, or_false] at hx; simp only [noUnder]
        cases Classical.em (z = y) <;> simp [*]

  theorem nofree_implies_noFUnder {M x y} : x ∉ fvar M → noFUnder x y M := by
    induction M <;> intro hx
    case v z => rfl
    case app M N IHM IHN =>
      rw [noFUnder]; rw [mem_fvar_app_iff, not_or] at hx
      rw [IHM hx.left, IHN hx.right]; rfl
    case lam z M IHM =>
      rw [notin_fvar_lam_iff] at hx
      cases Classical.em (x = z)
      case inl heqxz => cases heqxz; simp [noFUnder]
      case inr hnexz =>
        simp only [hnexz, or_false] at hx; simp only [noFUnder]
        cases Classical.em (z = y) <;> simp [*]

  theorem nobind_implies_noFUnder {M x y} : y ∉ bvar M → noFUnder x y M := by
    induction M <;> intro hy
    case v z => rfl
    case app M N IHM IHN =>
      rw [noFUnder]; rw [mem_bvar_app_iff, not_or] at hy
      rw [IHM hy.left, IHN hy.right]; rfl
    case lam z M IHM =>
      rw [mem_bvar_lam_iff, not_or] at hy
      cases Classical.em (x = z)
      case inl heqxz => cases heqxz; simp [noFUnder]
      case inr hnexz =>
        simp only [noFUnder, Ne.symm hnexz, decide_False, Bool.false_or]
        cases Classical.em (z = y) <;> simp_all

  theorem nobind_and_noFUnder_implies_noUnder {M x y} : x ∉ bvar M → noFUnder x y M → noUnder x y M := by
    induction M <;> intro hx hn
    case v z => rfl
    case app M N IHM IHN =>
      rw [noUnder]
      rw [noFUnder, Bool.and_eq_true] at hn
      rw [mem_bvar_app_iff, not_or] at hx
      rw [IHM hx.left hn.left, IHN hx.right hn.right]; rfl
    case lam z M IHM =>
      rw [noUnder]
      rw [noFUnder] at hn
      cases Classical.em (z = x)
      case inl heqzx => cases heqzx; rw [mem_bvar_lam_iff] at hx; simp at hx
      case inr hnezx =>
        simp only [hnezx, decide_False, Bool.false_or] at hn
        rw [mem_bvar_lam_iff, not_or] at hx
        cases Classical.em (z = y)
        case inl heqzy =>
          cases heqzy; simp [if_true] at hn ⊢
          rw [mem_avar, not_or]; apply And.intro hn hx.left
        case inr hnezy =>
          simp [hnezy] at hn ⊢; exact IHM hx.left hn

  theorem noFUnder_merge_by_rename {M x y z} : noFUnder x z M → noFUnder y z M → noFUnder y z (rename x y M) := by
    induction M <;> intro hxz hyz
    case v w => cases Classical.em (w = x) <;> simp [rename, noFUnder, *]
    case app M N IHM IHN =>
      rw [noFUnder, Bool.and_eq_true] at hxz hyz; rw [rename, noFUnder]
      rw [IHM hxz.left hyz.left, IHN hxz.right hyz.right]; rfl
    case lam w M IHM =>
      cases Classical.em (w = x)
      case inl heqwx => cases heqwx; simp [rename, *]
      case inr hnewx =>
        simp only [rename, noFUnder, hnewx, if_false, decide_False, Bool.false_or] at hxz hyz ⊢
        cases Classical.em (w = y)
        case inl heqwy => cases heqwy; simp
        case inr hnewy =>
          simp only [hnewy, if_false, decide_False, Bool.false_or] at hxz hyz ⊢
          cases Classical.em (w = z)
          case inl heqwz =>
            cases heqwz; simp only [if_true, decide_eq_true_iff] at hxz hyz ⊢
            rw [rename_nofree_same hxz]; assumption
          case inr hnewz =>
            simp only [hnewz, if_false] at hxz hyz ⊢
            exact IHM hxz hyz

  theorem Rename_implies_noFUnder {M N x y} : Rename x y M N → noFUnder x y M := by
    induction M generalizing N <;> intro hMN
    case v z => rfl
    case app M P IHM IHP =>
      cases hMN
      case app M' P' HM' HP' => rw [noFUnder, IHM HM', IHP HP']; rfl
    case lam z M IHM =>
      cases hMN
      case lam₁ hy => simp [noFUnder]
      case lam₂ N hnezx hnezy hr =>
        rw [noFUnder]; simp only [*, decide_False, Bool.false_or, if_false]
        apply IHM hr

  theorem noFUnder_refl {M x} : noFUnder x x M := by
    apply Rename_implies_noFUnder (N := M); apply Rename_refl

end NoUnder


/--
  Bound variable uniform renaming. This only makes sense when `y ∉ FV(M) ∪ BV(M)`
-/
def bvUR (x y : String) : Λ → Λ
| .v z => .v z
| .app M N => .app (bvUR x y M) (bvUR x y N)
| .lam z M => if z = x then .lam y (rename x y (bvUR x y M)) else (.lam z (bvUR x y M))

section BoundVariableUniformRenaming

  theorem bvUR_size_eq {M x y} : size (bvUR x y M) = size M := by
    induction M
    case v z => rfl
    case app M N IHM IHN => simp only [bvUR, size]; rw [IHM, IHN]
    case lam z M IHM =>
      rw [bvUR, size]; rw [Logic.ite_map (f:=size)]
      simp only [size, rename_size_eq, ite_id, IHM]

  theorem bvUR_structEq {M x y} : M =ₛ bvUR x y M := by
    rw [structEq]; induction M
    case v z => rfl
    case app M N IHM IHN => simp only [struct, bvUR, ← IHM, ← IHN]
    case lam z M IHM =>
      rw [bvUR, Logic.ite_map (f:=struct)]
      simp only [struct, ← IHM, ← (Eq.mp structEq_eq rename_structEq), ite_id]

  theorem bvUR_refl {M x} : bvUR x x M = M := by
    induction M
    case v z => rfl
    case app M N IHM IHN => rw [bvUR, IHM, IHN]
    case lam z M IHM =>
      simp only [bvUR, IHM, rename_refl]
      cases Classical.em (z = x) <;> simp [*]

  theorem bvUR_nobind_same {M x y} : x ∉ bvar M → bvUR x y M = M := by
    induction M <;> intro h
    case v z => rfl
    case app M N IHM IHN =>
      rw [mem_bvar_app_iff, not_or] at h; rw [bvUR, IHM h.left, IHN h.right]
    case lam z M IHM =>
      rw [mem_bvar_lam_iff, not_or] at h
      simp [bvUR, Ne.symm h.right, IHM h.left]

  theorem bvUR_fvar_upper {M x y} : ∀ {z}, z ∈ fvar (bvUR x y M) → z ∈ fvar M := by
    induction M generalizing x y <;> intro z hz
    case v w => exact hz
    case app M N IHM IHN =>
      rw [bvUR] at hz; rw [mem_fvar_app_iff] at hz ⊢
      cases hz
      case inl hz => exact Or.inl (IHM hz)
      case inr hz => exact Or.inr (IHN hz)
    case lam w M IHM =>
      rw [bvUR] at hz; rw [mem_fvar_lam_iff]
      cases Classical.em (w = x)
      case inl heqwx =>
        cases heqwx; simp [if_true, mem_fvar_lam_iff] at hz
        have hzbM := Or.resolve_right (rename_fvar_upper hz.left) hz.right
        apply And.intro (IHM hzbM.left) hzbM.right
      case inr hnewx =>
        simp [hnewx, if_false] at hz
        rw [mem_fvar_lam_iff] at hz
        apply And.intro (IHM hz.left) hz.right

  theorem bvUR_fvar_notin_then_notin {M x y z} : z ∉ fvar M → z ∉ fvar (bvUR x y M) := fun h => h ∘ bvUR_fvar_upper

  theorem bvUR_bvar {M x y} :
    (x ∈ bvar M → ∀ {z}, z ∈ bvar (bvUR x y M) ↔ (z ∈ bvar M ∧ z ≠ x) ∨ z = y) ∧
    (x ∉ bvar M → bvar (bvUR x y M) = bvar M) := by
    induction M generalizing x y
    case v _ => simp [bvUR, bvar]
    case app M N IHM IHN =>
      simp only [bvUR, mem_bvar_app_iff]; simp only [bvar, not_or]
      apply And.intro
      case left =>
        intro hx z
        cases Classical.em (x ∈ M.bvar)
        case inl hxM =>
          rw [IHM.left hxM]
          cases Classical.em (x ∈ N.bvar)
          case inl hxN =>
            rw [IHN.left hxN]
            rw [← or_or_distrib_right, ← or_and_right]
          case inr hxN =>
            rw [IHN.right hxN, Logic.or_2_3_right, Logic.or_iff_or_iff_not_imp_right]
            intro hnezy; rw [or_and_right, Logic.or_iff_or_iff_not_imp_left]
            intro hz; rw [Classical.not_and_iff_or_not_not, Classical.not_not] at hz
            apply Iff.symm; rw [and_iff_left_iff_imp]; intro hz' heqzx; cases heqzx
            exact hxN hz'
        case inr hxM =>
          rw [IHM.right hxM]
          cases Classical.em (x ∈ N.bvar)
          case inl hxN =>
            rw [IHN.left hxN, ←or_assoc, Logic.or_iff_or_iff_not_imp_right]
            intro hnezy; rw [or_and_left, Logic.and_iff_and_iff_not_imp_left]
            intro _; rw [or_iff_right_iff_imp]; intro hz heqzx
            cases heqzx; exact hxM hz
          case inr hxN => simp [hxM, hxN] at hx
      case right =>
        intro hx; rw [IHM.right hx.left, IHN.right hx.right]
    case lam z M IHM =>
      simp only [bvUR]
      cases Classical.em (z = x)
      case inl heqzx =>
        cases heqzx; simp only [if_true, mem_bvar_lam_iff]; simp only [bvar]
        apply And.intro
        case left =>
          intro _ w; rw [Logic.or_iff_or_iff_not_imp_right]; intro hnewy
          rw [rename_bvar, Logic.or_resolve_2_3]
          cases Classical.em (z ∈ M.bvar)
          case inl hz => rw [IHM.left hz]; simp [hnewy]
          case inr hz =>
            rw [IHM.right hz]; apply Iff.symm; rw [and_iff_left_iff_imp]
            intro hw heqwz; cases heqwz; exact hz hw
        case right => simp
      case inr hnezx =>
        simp only [hnezx, if_false, mem_bvar_lam_iff]; simp only [bvar]
        apply And.intro
        case left =>
          intro hx w; have hx' : x ∈ M.bvar := Or.resolve_right hx (Ne.symm hnezx)
          rw [IHM.left hx', Logic.or_2_3_right, Logic.or_iff_or_iff_not_imp_right]
          intro hnewy; rw [and_or_right, Logic.and_iff_and_iff_not_imp_left]
          intro hw; rw [or_iff_left_iff_imp]; intro heqwz
          cases heqwz; exact hnezx
        case right =>
          intro hx; rw [not_or] at hx; rw [IHM.right hx.left]

  theorem bvUR_bvar_in {M x y} : x ∈ bvar M → ∀ {z}, z ∈ bvar (bvUR x y M) ↔ (z ∈ bvar M ∧ z ≠ x) ∨ z = y :=
    bvUR_bvar.left

  theorem bvUR_bvar_notin {M x y} : x ∉ bvar M → bvar (bvUR x y M) = bvar M :=
    bvUR_bvar.right

  theorem bvUR_bvar_upper {M x y} : ∀ {z}, z ∈ bvar (bvUR x y M) → (z ∈ bvar M ∧ z ≠ x) ∨ z = y := by
    intro z; cases Classical.em (x ∈ bvar M)
    case inl hx => rw [bvUR_bvar_in hx]; simp
    case inr hx =>
      rw [bvUR_bvar_notin hx]; intro hz
      cases Classical.em (z = y)
      case inl heqzy => exact Or.inr heqzy
      case inr hnezy =>
        apply Or.inl (And.intro hz _)
        intro heqzx; cases heqzx; contradiction

  theorem bvUR_bvar_neq_notin_then_notin {M x y z} : z ≠ y → z ∉ bvar M → z ∉ bvar (bvUR x y M) := by
    intro hnezy hz h; have h' := bvUR_bvar_upper h; simp [hz, hnezy] at h'

  theorem bvUR_bvar_neq_notin {M x y} : x ≠ y → x ∉ bvar (bvUR x y M) := by
    intro hnexy hx; have hx' := bvUR_bvar_upper hx; simp [hnexy] at hx'

  theorem bvUR_avar_neq_notin_then_notin {M x y z} : z ≠ y → z ∉ avar M → z ∉ avar (bvUR x y M) := by
    intro hnezy hz; rw [notin_avar] at hz; rw [notin_avar]
    apply And.intro ?b ?f
    case b => exact bvUR_fvar_notin_then_notin hz.left
    case f => exact bvUR_bvar_neq_notin_then_notin hnezy hz.right

  theorem avUR_size_eq {M x y} : size (rename x y (bvUR x y M)) = size M := Eq.trans rename_size_eq bvUR_size_eq

  theorem avUR_structEq {M x y} : M =ₛ rename x y (bvUR x y M) := structEq_trans bvUR_structEq rename_structEq

  theorem avUR_app {M N x y} : rename x y (bvUR x y (M @@ N)) = rename x y (bvUR x y M) @@ rename x y (bvUR x y N) := rfl

  theorem avUR_lam {M z x y} : rename x y (bvUR x y (.lam z M)) =
    if z = x then .lam y (rename x y (bvUR x y M)) else .lam z (rename x y (bvUR x y M)) := by
    rw [bvUR]
    cases Classical.em (z = x)
    case inl heqzx =>
      simp only [heqzx, if_true, rename, rename_idem']
      cases Classical.em (y = x) <;> simp [*]
    case inr hnezx => simp only [hnezx, if_false, rename]

  theorem rename_bvUR_eq_bvUR_rename_α {M x y z} : rename x z (bvUR x y M) = bvUR x y (rename x z M) := by
    induction M generalizing x y z
    case v w => cases Classical.em (w = x) <;> simp [rename, bvUR, *]
    case app M N IHM IHN => simp only [rename, bvUR]; rw [IHM, IHN]
    case lam w M IHM =>
      cases Classical.em (w = x)
      case inl heqwx =>
        cases heqwx
        simp only [rename, bvUR, if_true, IHM]
        cases Classical.em (y = w)
        case inl heqyw =>
          cases Classical.em (y = z) <;> simp [*]
        case inr hneyw =>
          simp only [hneyw, if_false]; rw [← IHM, rename_idem_α (Ne.symm hneyw)]
      case inr hnewx =>
        simp only [hnewx, rename, bvUR, if_false]
        rw [IHM]

  theorem rename_bvUR_eq_bvUR_rename_β {M x y z} : rename x z (bvUR y z M) = bvUR y z (rename x z M) := by
    induction M generalizing x y z
    case v w => cases Classical.em (w = x) <;> simp [rename, bvUR, *]
    case app M N IHM IHN => simp only [rename, bvUR]; rw [IHM, IHN]
    case lam w M IHM =>
      cases Classical.em (w = x)
      case inl heqwx =>
        cases heqwx
        simp only [rename, bvUR, if_true, IHM]
        cases Classical.em (w = y)
        case inl heqyw =>
          simp only [heqyw, if_true, rename]
          cases Classical.em (z = y)
          case inl heqzy => simp [*]
          case inr hnezy => simp only [hnezy, if_false]; rw [← IHM, rename_idem']
        case inr hneyw => simp [hneyw, rename]
      case inr hnewx =>
        simp only [hnewx, rename, bvUR, if_false]
        cases Classical.em (w = y)
        case inl heqyw =>
          simp only [heqyw, if_true, rename]
          cases Classical.em (z = x)
          case inl heqzx => simp [heqzx, rename_refl]
          case inr hnezx => simp [hnezx, ← IHM, rename_idem_β]
        case inr hneyw =>
          simp only [hneyw, hnewx, if_false, rename]; rw [IHM]

  theorem rename_bvUR_eq_bvUR_rename_γ {M x y z} : noFUnder x y M → x ≠ z → rename x y (bvUR y z M) = bvUR y z (rename x y M) := by
    induction M <;> intro hno hnezx
    case v w => simp only [rename, bvUR, ← Logic.ite_map]
    case app M N IHM IHN =>
      rw [noFUnder, Bool.and_eq_true_iff] at hno
      simp only [bvUR, rename, IHM hno.left hnezx, IHN hno.right hnezx]
    case lam w M IHM =>
      rw [noFUnder, Bool.or_eq_true_iff, decide_eq_true_iff] at hno
      cases hno
      case inl heqwx =>
        cases heqwx; simp only [rename, bvUR]
        cases Classical.em (x = y)
        case inl heqxy => cases heqxy; simp [rename_refl]
        case inr hnexy => simp [hnexy, rename]
      case inr hite =>
        simp only [rename, bvUR]
        rw [Logic.ite_map (f:=rename x y), Logic.ite_map (f:=bvUR y z)]
        simp only [rename, bvUR, Ne.symm hnezx, if_false]
        cases Classical.em (w = y)
        case inl heqwy =>
          cases heqwy
          cases Classical.em (y = x)
          case inl heqyx => cases heqyx; simp [rename_refl]
          case inr hneyx =>
            simp only [if_true, decide_eq_true_iff] at hite
            simp only [hneyx, if_true, if_false, ← IHM (nofree_implies_noFUnder hite) hnezx]
            have hxBM : x ∉ fvar (bvUR y z M) := by
              intro h; have h' := bvUR_fvar_upper h; exact hite h'
            have hxRBM : x ∉ fvar (rename y z (bvUR y z M)) :=
              rename_fvar_neq_notin_then_notin hnezx hxBM
            rw [rename_nofree_same hxBM, rename_nofree_same hxRBM]
        case inr hnewy =>
          simp only [hnewy, if_false] at hite
          simp [hnewy, IHM hite hnezx]

  theorem avUR_nofree_eq_bvUR {M x y} : x ∉ fvar M → rename x y (bvUR x y M) = bvUR x y M := by
    intro hx; rw [rename_bvUR_eq_bvUR_rename_α]; rw [rename_nofree_same hx]

  theorem avUR_nobind_eq_rename {M x y} : x ∉ bvar M → rename x y (bvUR x y M) = rename x y M := by
    intro hx; rw [bvUR_nobind_same hx]

  theorem avUR_revert {M x y} : y ∉ avar M → rename y x (bvUR y x (rename x y (bvUR x y M))) = M := by
    induction M generalizing x y <;> intro h
    case v z =>
      rw [mem_avar_var_iff] at h
      cases Classical.em (z = x) <;> simp [bvUR, rename, Ne.symm h, *]
    case app M N IHM IHN =>
      rw [mem_avar_app_iff, not_or] at h
      rw [avUR_app, avUR_app, IHM h.left, IHN h.right]
    case lam z M IHM =>
      rw [mem_avar_lam_iff, not_or] at h
      cases Classical.em (z = x) <;> simp [avUR_lam, Ne.symm h.right, *]

  theorem bvUR_revert {M x y} : y ∉ avar M → bvUR y x (bvUR x y M) = M := by
    induction M generalizing x y <;> intro h
    case v z => rfl
    case app M N IHM IHN =>
      rw [mem_avar_app_iff, not_or] at h
      rw [bvUR, bvUR, IHM h.left, IHN h.right]
    case lam z M IHM =>
      rw [mem_avar_lam_iff, not_or] at h
      cases Classical.em (z = x)
      case inl heqzx => simp only [bvUR, heqzx, if_true]; rw [avUR_revert h.left]
      case inr hnezx => simp [bvUR, hnezx, Ne.symm h.right, IHM h.left]

  theorem bvUR_revert_after_rename {M x y z} : z ∉ avar M → bvUR z y (Λ.rename x y (bvUR y z M)) = Λ.rename x y M := by
    intro hz; rw [← rename_bvUR_eq_bvUR_rename_β, bvUR_revert hz]

  theorem Rename_revert_by_bvUR {M N x y z} : (M -[ x ⇒ y ]- N) → z ≠ x → (bvUR x z N -[ y ⇒ x ]- bvUR x z M) := by
    induction M generalizing N <;> intro hr hz
    case v w =>
      cases hr
      case v₁ => simp only [bvUR]; exact Rename.v₁
      case v₂ hnewx hnewy => simp only [bvUR]; exact Rename.v₂ hnewy hnewx
    case app P Q IHP IHQ =>
      cases hr
      case app P' Q' HP' HQ' =>
        simp only [bvUR]; exact Rename.app (IHP HP' hz) (IHQ HQ' hz)
    case lam w M IHM =>
      cases hr
      case lam₁ hy =>
        simp only [bvUR, if_true]
        cases Classical.em (y = z)
        case inl heqyz => cases heqyz; exact Rename.lam₁ (Or.inl (rename_fvar_neq_notin (Ne.symm hz)))
        case inr hneyz =>
          cases Classical.em (y = x)
          case inl heqyx => cases heqyx; exact Rename_refl
          case inr hneyx =>
            have hy' := Or.resolve_right hy hneyx; clear hy
            have hxFBM : x ∉ fvar (rename x z (bvUR x z M)) := rename_fvar_neq_notin (Ne.symm hz)
            have hxBBM : x ∉ bvar (rename x z (bvUR x z M)) :=
              by rw [rename_bvar]; exact bvUR_bvar_neq_notin (Ne.symm hz)
            have hxABM : x ∉ avar (rename x z (bvUR x z M)) := notin_avar.mpr (And.intro hxFBM hxBBM)
            have hyFBM : y ∉ fvar (rename x z (bvUR x z M)) :=
              rename_fvar_neq_notin_then_notin hneyz (bvUR_fvar_notin_then_notin hy')
            exact Rename.lam₂ (Ne.symm hneyz) hz (rename_implies_Rename_if_noall (Or.inl hxABM) (Eq.symm (rename_nofree_same hyFBM)))
      case lam₂ N hnewx hnewy hr =>
       simp only [bvUR, hnewx, if_false]
       exact Rename.lam₂ hnewy hnewx (IHM hr hz)

  theorem noFUnder_merge_by_bvUR {M x y z} : noFUnder x y M → noFUnder x z M → noFUnder x z (bvUR y z M) := by
    induction M generalizing x y z <;> intro hny hnz
    case v w => rfl
    case app M N IHM IHN =>
      simp only [noFUnder, bvUR, Bool.and_eq_true_iff] at hny hnz ⊢
      rw [IHM hny.left hnz.left, IHN hny.right hnz.right]; trivial
    case lam w M IHM =>
      rw [bvUR]
      cases Classical.em (w = y)
      case inl heqwy =>
        cases heqwy; simp only [if_true]
        simp only [noFUnder, if_true, Bool.or_eq_true_iff, decide_eq_true_eq] at hny hnz ⊢
        cases hny
        case inl heqwx =>
          cases heqwx; rw [Classical.or_iff_not_imp_left]
          intro hnezw; apply rename_fvar_neq_notin (Ne.symm hnezw)
        case inr hnewx =>
          rw [Classical.or_iff_not_imp_left]
          intro hnezx hx; have hx' := rename_fvar_upper hx
          simp only [Ne.symm hnezx, or_false] at hx'
          exact hnewx (bvUR_fvar_upper hx'.left)
      case inr hnewy =>
        simp only [hnewy, if_false, noFUnder] at hny hnz ⊢
        cases Classical.em (w = x)
        case inl heqwx => cases heqwx; simp
        case inr hnewx =>
          simp only [hnewx, decide_False, Bool.false_or] at hny hnz ⊢
          cases Classical.em (w = z)
          case inl heqwz =>
            cases heqwz; simp only [if_true, decide_eq_true_iff] at hnz ⊢
            exact fun hx => hnz (bvUR_fvar_upper hx)
          case inr hnewz =>
            simp only [hnewz, if_false] at hnz ⊢
            apply IHM hny hnz

end BoundVariableUniformRenaming


def sxchg (x y z : String) := if z = x then y else (if z = y then x else z)

-- Exchange the role of variables `x` and `y`
def vxchg (x y : String) : Λ → Λ
| v z => .v (sxchg x y z)
| .app M N => vxchg x y M @@ vxchg x y N
| .lam z M => .lam (sxchg x y z) (vxchg x y M)

section VariableExchange

  theorem sxchg₁ {x y} : sxchg x y x = y := by simp [sxchg]

  theorem sxchg₂ {x y} : sxchg x y y = x := by simp [sxchg]

  theorem sxchg₃ {x y z} : z ≠ x → z ≠ y → sxchg x y z = z := by intro h₁ h₂; simp [sxchg, *]

  theorem sxchg_symm {x y z} : sxchg x y z = sxchg y x z := by
    simp only [sxchg]; cases Classical.em (z = x)
    case inl heqzx => cases heqzx; cases Classical.em (x = y) <;> simp [*]
    case inr hnezx => simp only [hnezx, if_false]

  theorem sxchg_invo {x y z} : sxchg x y (sxchg x y z) = z := by
    simp only [sxchg]; cases Classical.em (z = x) <;> cases Classical.em (z = y) <;> simp [*]

  theorem sxchg_isom {x y z₁ z₂} : z₁ = z₂ ↔ sxchg x y z₁ = sxchg x y z₂ := by
    apply Iff.intro <;> intro h
    case mp => rw [h]
    case mpr => rw [← @sxchg_invo x y z₁, ← @sxchg_invo x y z₂]; rw [h]

  theorem sxchg_ite {x y u v} {b : Prop} [inst : Decidable b] : sxchg x y (if b then u else v) = if b then sxchg x y u else sxchg x y v :=
    by cases inst <;> simp [*]

  theorem vxchg_symm {M x y} : vxchg x y M = vxchg y x M := by
    induction M
    case v z => simp only [vxchg]; rw [sxchg_symm]
    case app M N IHM IHN => simp [vxchg, IHM, IHN]
    case lam z M IHM => simp only [vxchg]; rw [@sxchg_symm x y, IHM]

  theorem vxchg_invo {M x y} : vxchg x y (vxchg x y M) = M := by
    induction M
    case v z => simp only [vxchg]; rw [sxchg_invo]
    case app M N IHM IHN => simp [vxchg, IHM, IHN]
    case lam z M IHM => simp only [vxchg]; rw [@sxchg_invo x y, IHM]

  theorem noall_vxchg_eq_avUR₁ {M x y} : x ∉ avar M → vxchg x y M = rename y x (bvUR y x M) := by
    induction M <;> intro hx
    case v z =>
      rw [mem_avar_var_iff] at hx;
      simp only [vxchg, sxchg, rename, bvUR, Ne.symm hx, if_false]
      cases Classical.em (z = y) <;> simp [*]
    case app M N IHM IHN =>
      rw [mem_avar_app_iff, not_or] at hx
      simp only [vxchg, rename]
      rw [IHM hx.left, IHN hx.right]
    case lam z M IHM =>
      rw [mem_avar_lam_iff, not_or] at hx
      rw [vxchg, avUR_lam]
      cases Classical.em (z = y)
      case inl heqzy => cases heqzy; simp [sxchg₂, ← IHM hx.left]
      case inr hnezy => simp only [hnezy, sxchg₃ (Ne.symm hx.right) hnezy, if_false, ← IHM hx.left]

  theorem noall_vxchg_eq_avUR₂ {M x y} : y ∉ avar M → vxchg x y M = rename x y (bvUR x y M) := by
    intro h; rw [vxchg_symm]; apply noall_vxchg_eq_avUR₁ h

  theorem vxchg_in_fvar {M x u v} : x ∈ fvar M ↔ sxchg u v x ∈ fvar (vxchg u v M) := by
    induction M
    case v z => simp only [vxchg, mem_fvar_var_iff]; rw [← sxchg_isom]
    case app M N IHM IHN => simp only [vxchg, mem_fvar_app_iff]; rw [← IHM, ← IHN]
    case lam z M IHM => simp [vxchg, mem_fvar_lam_iff, ← IHM, ← sxchg_isom]

  theorem vxchg_in_bvar {M x u v} : x ∈ bvar M ↔ sxchg u v x ∈ bvar (vxchg u v M) := by
    induction M
    case v _ => simp [bvar]
    case app M N IHM IHN => simp only [vxchg, mem_bvar_app_iff]; rw [← IHM, IHN]
    case lam z M IHM => simp [vxchg, mem_bvar_lam_iff, ← IHM, ← sxchg_isom]

  theorem vxchg_in_avar {M x u v} : x ∈ avar M ↔ sxchg u v x ∈ avar (vxchg u v M) := by
    simp [mem_avar, ← vxchg_in_fvar, ← vxchg_in_bvar]

  theorem vxchg_rename {M x y u v} : vxchg u v (rename x y M) = rename (sxchg u v x) (sxchg u v y) (vxchg u v M) := by
    induction M
    case v z =>
      -- Use congruence theorems related to `ite`, plus `sxchg_isom`
      simp only [rename, vxchg, ← Logic.ite_map]
      apply congrArg; apply congrArg
      apply ite_congr ?eq <;> try (intros; rfl; done)
      case eq => rw [← sxchg_isom]
    case app M N IHM IHN => simp only [rename, vxchg, IHM, IHN]
    case lam z M IHM =>
      simp only [rename, vxchg, ← Logic.ite_map, ← IHM]
      apply congrArg; apply congrArg
      apply ite_congr ?eq <;> try (intros; rfl; done)
      case eq => rw [← sxchg_isom]

  private theorem vxchg_Rename_lemma {M N x y u v} : (M -[ x ⇒ y ]- N) → (vxchg u v M -[sxchg u v x ⇒ sxchg u v y]- vxchg u v N) := by
    induction M generalizing N <;> intro h
    case v z =>
      cases h
      case v₁ => exact Rename.v₁
      case v₂ hnezx hnezy => exact Rename.v₂ (hnezx ∘ sxchg_isom.mpr) (hnezy ∘ sxchg_isom.mpr)
    case app P Q IHP IHQ =>
      cases h
      case app P' Q' HP' HQ' =>
      exact Rename.app (IHP HP') (IHQ HQ')
    case lam z M IHM =>
      cases h
      case lam₁ hy =>
        simp only [vxchg]; apply Rename.lam₁
        exact Or.elim hy (fun hy => Or.inl (hy ∘ vxchg_in_fvar.mpr)) (fun hy => Or.inr (sxchg_isom.mp hy))
      case lam₂ M' hnezx hnezy hr =>
        exact Rename.lam₂ (hnezx ∘ sxchg_isom.mpr) (hnezy ∘ sxchg_isom.mpr) (IHM hr)

  theorem vxchg_Rename {M N x y u v} : (M -[ x ⇒ y ]- N) ↔ (vxchg u v M -[sxchg u v x ⇒ sxchg u v y]- vxchg u v N) := by
    apply Iff.intro <;> intro h
    case mp => exact vxchg_Rename_lemma h
    case mpr =>
      have h' := vxchg_Rename_lemma (u:=u) (v:=v) h;
      simp only [sxchg_invo, vxchg_invo] at h'; assumption

  theorem vxchg_bvUR {M x y u v} : vxchg u v (bvUR x y M) = bvUR (sxchg u v x) (sxchg u v y) (vxchg u v M) := by
    induction M
    case v z => simp [bvUR, vxchg]
    case app M N IHM IHN => simp only [bvUR, vxchg, IHM, IHN]
    case lam z M IHM =>
      simp only [bvUR, vxchg, ← IHM]
      conv => enter [1]; rw [Logic.ite_map (f:=vxchg u v)]
      simp only [vxchg, ← vxchg_rename]
      apply ite_congr ?eq <;> try (intros; rfl; done)
      case eq => rw [← sxchg_isom]

end VariableExchange

/--
  One-step `α` conversion, denoted as `→α`

  We use the most stringent requirement here:
    Only allow renaming if the target variable is neither a free nor a bound variable
-/
inductive AlphaStep : Λ → Λ → Prop where
  | rename : ∀ {M N x y}, y ∉ avar M → (M -[ x ⇒ y ]- N) → AlphaStep (.lam x M) (.lam y N)
  | app₁ : ∀ {M N L}, AlphaStep M N → AlphaStep (M @@ L) (N @@ L)
  | app₂ : ∀ {M N L}, AlphaStep M N → AlphaStep (L @@ M) (L @@ N)
  | lam : ∀ {M N x}, AlphaStep M N → AlphaStep (.lam x M) (.lam x N)

scoped infix:50 " →α " => AlphaStep

/--
  `α` equivalence, denoted as `=α`

  Note that we don't give `AlphaEquiv` the `symm` constructor here. In other
  words, what we've defined here, by semantics, should be denoted as `↠α`.
  However, we'll prove later that `(M →α N) → (N ↠α N)`, i.e. `↠α` is a symmetric
  relation. Therefore, we can identify `↠α` with `=α`
-/
inductive AlphaEquiv : Λ → Λ → Prop where
  | refl  : ∀ {M}, AlphaEquiv M M
  | step  : ∀ {M N}, AlphaStep M N → AlphaEquiv M N
  | trans : ∀ {M N P}, AlphaEquiv M N → AlphaEquiv N P → AlphaEquiv M P

scoped infix:50 " =α " => AlphaEquiv

section Alpha

  theorem AlphaStep.size_eq {M N} : M →α N → size M = size N := by
    intro h; induction h
    case rename M N x y _ hr => simp only [size, Rename_size_eq hr]
    case app₁ M N L _ IH => simp only [size, IH]
    case app₂ M N L _ IH => simp only [size, IH]
    case lam M N _ _ IH => simp only [size, IH]

  theorem AlphaEquiv.size_eq {M N} : M =α N → size M = size N := by
    intro h; induction h
    case refl M => rfl
    case step M N hMN => exact AlphaStep.size_eq hMN
    case trans M P N hMP hPN IHM IHN => rw [IHM, IHN]

  theorem AlphaStep.structEq {M N} : M →α N → M =ₛ N := by
    intro h; induction h
    case rename M N x y hy hr => rw [structEq_lam_iff]; exact Rename_structEq hr
    case app₁ M N L _ IH => exact structEq_app_iff.mpr (And.intro IH rfl)
    case app₂ M N L _ IH => exact structEq_app_iff.mpr (And.intro rfl IH)
    case lam M N x hMN IH => rw [structEq_lam_iff]; exact IH

  theorem AlphaEquiv.structEq {M N} : M =α N → M =ₛ N := by
    intro h; induction h
    case refl => rfl
    case step M N hMN => exact AlphaStep.structEq hMN
    case trans M P N _ _ IHM IHP => exact structEq_trans IHM IHP

  theorem AlphaEquiv.of_eq {M N} : M = N → M =α N := by intro h; rw [h]; exact AlphaEquiv.refl

  theorem AlphaEquiv.app₁ {M N L} : M =α N → M @@ L =α N @@ L := by
    intro h; induction h
    case refl M => exact AlphaEquiv.refl
    case step M N HMN => exact AlphaEquiv.step (.app₁ HMN)
    case trans M' N' L' _ _ IHM IHN => exact AlphaEquiv.trans IHM IHN

  theorem AlphaEquiv.app₂ {M N L} : M =α N → L @@ M =α L @@ N := by
    intro h; induction h
    case refl M => exact AlphaEquiv.refl
    case step M N HMN => exact AlphaEquiv.step (.app₂ HMN)
    case trans M' N' L' _ _ IHM IHN => exact AlphaEquiv.trans IHM IHN

  theorem AlphaEquiv.app {M N P Q} : M =α N → P =α Q → M @@ P =α N @@ Q :=
    fun hMN hQP => AlphaEquiv.trans (.app₁ hMN) (.app₂ hQP)

  theorem AlphaEquiv.lam {M N z} : M =α N → .lam z M =α .lam z N := by
    intro h; induction h
    case refl M => exact AlphaEquiv.refl
    case step M N HMN => exact AlphaEquiv.step (.lam HMN)
    case trans M' N' L' _ _ IHM IHN => exact AlphaEquiv.trans IHM IHN

  theorem AlphaStep.fvar_eq_fvar {M N} : M →α N → (∀ s, s ∈ fvar M ↔ s ∈ fvar N) := by
    intro h; induction h <;> intro s
    case rename M' N' x y _ IH =>
      simp only [mem_fvar_lam_iff]
      have hy := Rename_exists_then_nofree IH
      cases Classical.em (x ∈ fvar M')
      case inl h =>
        rw [(Rename_fvar IH).left h, Logic.or_resolve_2_3]
        apply Iff.symm; rw [and_iff_left_iff_imp]
        intro ⟨hsM, hnesx⟩ heqsy; cases heqsy
        cases hy <;> contradiction
      case inr h =>
        rw [(Rename_fvar IH).right h, Logic.and_iff_and_iff_not_imp_left]
        intro hsM; cases hy
        case inl =>
          have hnesx : s ≠ x := by intro heqsx; cases heqsx; contradiction
          have hnesy : s ≠ y := by intro heqsy; cases heqsy; contradiction
          simp [hnesx, hnesy]
        case inr heqyx => rw [heqyx]
    case app₁ M N L _ IH => simp only [mem_fvar_app_iff]; rw [IH]
    case app₂ M N L _ IH => simp only [mem_fvar_app_iff]; rw [IH]
    case lam M N x _ IH => simp only [mem_fvar_lam_iff]; rw [IH]

  theorem AlphaEquiv.fvar_eq_fvar {M N} : M =α N → (∀ s, s ∈ fvar M ↔ s ∈ fvar N) := by
    intro h; induction h <;> intro s
    case refl P => simp
    case step M' N' hM'N' => exact AlphaStep.fvar_eq_fvar hM'N' s
    case trans M' N' P' _ _ IHM IHN => rw [IHM, IHN]

  theorem AlphaStep.struct_var_left {M x} : .v x →α M → M = .v x := by intro h; cases h

  theorem AlphaStep.struct_var_right {M x} : M →α .v x → M = .v x := by intro h; cases h

  theorem AlphaStep.struct_app_left {M N P} : M @@ N →α P → ∃ M' N', P = M' @@ N' := by
    intro h; cases h
    case app₁ P _ => exists P, N
    case app₂ P _ => exists M, P

  theorem AlphaStep.struct_app_right {M N P} : P →α M @@ N → ∃ M' N', P = M' @@ N' := by
    intro h; cases h
    case app₁ P _ => exists P, N
    case app₂ P _ => exists M, P

  theorem AlphaStep.struct_lam_left {M N z} : .lam z M →α N → ∃ M' z', N = .lam z' M' := by
    intro h; cases h
    case rename N z' _ hr => exists N, z'
    case lam N HMN => exists N, z

  theorem AlphaStep.struct_lam_right {M N z} : N →α .lam z M → ∃ M' z', N = .lam z' M' := by
    intro h; cases h
    case rename N z' _ hr => exists N, z'
    case lam N HMN => exists N, z

  theorem AlphaEquiv.struct_var_left {M x} : .v x =α M → M = .v x := by
    generalize hN : v x = N; intro h; revert hN
    induction h generalizing x <;> intro h <;> cases h
    case refl => rfl
    case step h => rw [AlphaStep.struct_var_left h]
    case trans M N hMN IHN hxM IHM => cases IHM rfl; apply IHN rfl

  theorem AlphaEquiv.struct_var_right {M x} : M =α .v x → M = .v x := by
    generalize hN : v x = N; intro h; revert hN
    induction h generalizing x <;> intro h <;> cases h
    case refl => rfl
    case step h => rw [AlphaStep.struct_var_right h]
    case trans M N hMN IHN hxM IHM => cases IHM rfl; apply IHN rfl

  theorem AlphaEquiv.struct_app_left {M N P} : M @@ N =α P → ∃ M' N', P = M' @@ N' := by
    generalize h : M @@ N = A; intro hAP; revert h
    induction hAP generalizing M N <;> intro h
    case refl Q => exists M, N; rw [← h]
    case step M' N' HMN =>
      rw [← h] at HMN; have ⟨M'', ⟨N'', h'⟩⟩ := HMN.struct_app_left
      exists M'', N''
    case trans M' N' P' _ _ IHN IHP =>
      have ⟨M'', ⟨N'', h'⟩⟩ := IHN h
      have ⟨M''', ⟨N''', h''⟩⟩ := IHP h'.symm
      exists M''', N'''

  theorem AlphaEquiv.struct_app_right {M N P} : P =α M @@ N → ∃ M' N', P = M' @@ N' := by
    generalize h : M @@ N = A; intro hAP; revert h
    induction hAP generalizing M N <;> intro h
    case refl Q => exists M, N; rw [← h]
    case step M' N' HMN =>
      rw [← h] at HMN; have ⟨M'', ⟨N'', h'⟩⟩ := HMN.struct_app_right
      exists M'', N''
    case trans M' N' P' _ _ IHN IHP =>
      have ⟨M'', ⟨N'', h'⟩⟩ := IHP h
      have ⟨M''', ⟨N''', h''⟩⟩ := IHN h'.symm
      exists M''', N'''

  theorem AlphaEquiv.struct_lam_left {M N z} : .lam z M =α N → ∃ M' z', N = .lam z' M' := by
    generalize h : Λ.lam z M = A; intro hAN; revert h
    induction hAN generalizing z M <;> intro h
    case refl Q => exists M, z; rw [← h]
    case step M' N' HMN =>
      rw [← h] at HMN; have ⟨M'', ⟨z', h'⟩⟩ := HMN.struct_lam_left
      exists M'', z'
    case trans M' N' P' _ _ IHN IHP =>
      have ⟨M'', ⟨z', h'⟩⟩ := IHN h
      have ⟨M''', ⟨z'', h''⟩⟩ := IHP h'.symm
      exists M''', z''

  theorem AlphaEquiv.struct_lam_right {M N z} : N =α .lam z M → ∃ M' z', N = .lam z' M' := by
    generalize h : Λ.lam z M = A; intro hAP; revert h
    induction hAP generalizing z M <;> intro h
    case refl Q => exists M, z; rw [← h]
    case step M' N' HMN =>
      rw [← h] at HMN; have ⟨M'', ⟨z, h'⟩⟩ := HMN.struct_lam_right
      exists M'', z
    case trans M' N' P' _ _ IHN IHP =>
      have ⟨M'', ⟨N'', h'⟩⟩ := IHP h
      have ⟨M''', ⟨N''', h''⟩⟩ := IHN h'.symm
      exists M''', N'''

  theorem rename_equiv_rename_bvUR {M x y} : y ∉ avar M → rename x y M =α rename x y (bvUR x y M) := by
    induction M generalizing x y <;> intro h
    case v z => rw [bvUR]; exact AlphaEquiv.refl
    case app M N IHM IHN =>
      rw [mem_avar_app_iff, not_or] at h; simp only [bvUR, rename]
      exact AlphaEquiv.app (IHM h.left) (IHN h.right)
    case lam z M IHM =>
      rw [mem_avar_lam_iff, not_or] at h; rw [bvUR]
      cases Classical.em (z = x)
      case inl heqzx =>
        have hneyx : y ≠ x := by intro heqyx; rw [← heqyx] at heqzx; exact (h.right heqzx.symm)
        simp only [heqzx, if_true, rename, hneyx, if_false];
        have halpha : lam x M →α lam y (rename x y M) := AlphaStep.rename h.left (Rename_rename_if_noall (Or.inl h.left))
        rw [rename_idem']; exact AlphaEquiv.trans (.step halpha) (.lam (IHM h.left))
      case inr hnezx =>
        simp only [hnezx, if_false, rename]
        exact AlphaEquiv.lam (IHM h.left)

  theorem bvUR_equiv_if_noUnder {M x y} : noUnder y x M → M =α bvUR x y M := by
    induction M generalizing x y
    case v z => intro _; rw [bvUR]; exact AlphaEquiv.refl
    case app M N IHM IHN =>
      intro h; rw [noUnder, Bool.and_eq_true_iff] at h
      rw [bvUR]; apply AlphaEquiv.app (IHM h.left) (IHN h.right)
    case lam z M IHM =>
      intro h; rw [noUnder] at h
      cases Classical.em (z = x)
      case inl heqzx =>
        simp only [bvUR, heqzx, if_true]
        simp only [heqzx, if_true, decide_eq_true_iff] at h
        have hr : Rename x y M (rename x y M) := Rename_rename_if_noall (Or.inl h)
        apply AlphaEquiv.trans (.step (.rename h hr)) (.lam (rename_equiv_rename_bvUR h))
      case inr hnezx =>
        simp only [bvUR, hnezx, if_false]
        simp only [hnezx, if_false] at h
        apply AlphaEquiv.lam (IHM h)

  theorem bvUR_equiv_if_noall {M x y} : y ∉ avar M → M =α bvUR x y M :=
    fun h => bvUR_equiv_if_noUnder (noall_implies_noUnder h)

  private theorem AlphaStep_vxchg_lemma {M N x y} : (M →α N) → (vxchg x y M →α vxchg x y N) := by
    intro h; induction h
    case rename M N z w hy hr => simp only [vxchg]; exact AlphaStep.rename (hy ∘ vxchg_in_avar.mpr) (vxchg_Rename.mp hr)
    case app₁ M N L _ IH => exact AlphaStep.app₁ IH
    case app₂ M N L _ IH => exact AlphaStep.app₂ IH
    case lam M N z _ IH => exact AlphaStep.lam IH

  theorem AlphaStep.vxchg {M N x y} : (M →α N) ↔ (vxchg x y M →α vxchg x y N) := by
    apply Iff.intro <;> intro h
    case mp => exact AlphaStep_vxchg_lemma h
    case mpr =>
      have h' := AlphaStep_vxchg_lemma (x:=x) (y:=y) h
      (repeat rw [vxchg_invo] at h'); assumption

  private theorem AlphaEquiv_vxchg_lemma {M N x y} : (M =α N) → (vxchg x y M =α vxchg x y N) := by
    intro h; induction h
    case refl M => exact AlphaEquiv.refl
    case step M N HMN => exact AlphaEquiv.step (AlphaStep.vxchg.mp HMN)
    case trans M P N _ _ IHMP IHPN => exact AlphaEquiv.trans IHMP IHPN

  theorem AlphaEquiv.vxchg {M N x y} : (M =α N) ↔ (vxchg x y M =α vxchg x y N) := by
    apply Iff.intro <;> intro h
    case mp => exact AlphaEquiv_vxchg_lemma h
    case mpr =>
      have h' := AlphaEquiv_vxchg_lemma (x:=x) (y:=y) h
      (repeat rw [vxchg_invo] at h'); assumption

  /-
    Idea: Given `M -[ x ⇒ y ]- N` and `z ∉ avar M ∧ z ≠ y`, we have
    · There are no free `x`s under `λy` in `M`, and `y ∉ fvar M ∨ y = x`.
      The case `y = x` is trivial, so we focus on `y ∉ fvar M`
    · There are no free `x`s under `λz` in `bvUR y z M`
    · There are no bindings `λy` in `bvUR y z M`
    · If `y ≠ x`, then `y ∉ avar M`
    · There are no `y`s under `λz` in `rename x y (bvUR y z M)`
    · Hence, `rename x y (bvUR y z M) =α bvUR z y (rename x y (bvUR y z M))`
    · Thus, `λx. M =α λy. bvUR z y (rename x y (bvUR y z M))`
      Note that `bvUR z y (rename x y (bvUR y z M)) = rename x y M = N`,
      hence `λx. M =α λy. N`
  -/
  private theorem AlphaEquiv_rename'_lemma {M N x y} : (M -[ x ⇒ y ]- N) → z ∉ avar M ∧ z ≠ y →
    .lam x M =α .lam y (bvUR z y (rename x y (bvUR y z M))) := by
    intro hr hz
    cases Classical.em (x = y)
    case inl heqxy => rw [heqxy, rename_refl, bvUR_revert hz.left]; exact AlphaEquiv.refl
    case inr hnexy =>
      have tr₁ : M =α bvUR y z M := bvUR_equiv_if_noall hz.left
      have hyFM : y ∉ fvar M := Or.resolve_right (Rename_exists_then_nofree hr) (Ne.symm hnexy)
      have hyFBM : y ∉ fvar (bvUR y z M) := bvUR_fvar_notin_then_notin hyFM
      have hyBBM : y ∉ bvar (bvUR y z M) := bvUR_bvar_neq_notin (Ne.symm hz.right)
      have hyBM : y ∉ avar (bvUR y z M) := by rw [mem_avar]; simp [hyFBM, hyBBM]
      have tr₂ : .lam x (bvUR y z M) =α .lam y (rename x y (bvUR y z M)) :=
        AlphaEquiv.step (.rename hyBM (Rename_rename_if_noall (Or.inl hyBM)))
      have hyBRBM : y ∉ (rename x y (bvUR y z M)).bvar := by rw [rename_bvar]; exact hyBBM
      have hzBM : z ∉ bvar M := by rw [mem_avar, not_or] at hz; simp [hz]
      have hnoF : noFUnder y z (rename x y (bvUR y z M)) = true := by
        apply noFUnder_merge_by_rename ?nx ?ny
        case nx => exact noFUnder_merge_by_bvUR (Rename_implies_noFUnder hr) (nobind_implies_noFUnder hzBM)
        case ny => exact nofree_implies_noFUnder hyFBM
      have tr₃ : rename x y (bvUR y z M) =α bvUR z y (rename x y (bvUR y z M)) :=
        bvUR_equiv_if_noUnder (nobind_and_noFUnder_implies_noUnder hyBRBM hnoF)
      exact AlphaEquiv.trans (.lam tr₁) (.trans tr₂ (.lam tr₃))

  theorem AlphaEquiv.rename' {M N x y} : (M -[ x ⇒ y ]- N) → .lam x M =α .lam y N := by
    intro hMN
    have ⟨z, hz⟩ := List.exists_string_not_in (y :: avar M)
    rw [List.mem_cons, not_or] at hz
    rw [Rename_eq_rename hMN]
    rw [← bvUR_revert_after_rename hz.right]
    apply AlphaEquiv_rename'_lemma hMN (And.symm hz)

  /-
    Idea: Given `noFUnder y x M` and `z ∉ avar M ∧ z ≠ x ∧ z ≠ y`, we have
    · Hence, `x ∉ fvar (rename x y M) ∨ y = x`
      The case `y = x` is trivial, so we focus on `y ∉ fvar M`
    · Hence, `x ∉ avar (bvUR x z (rename x y M))`
    · Hence, `λy. bvUR x z (rename x y M) =α λx. rename y x (bvUR x z (rename x y M))`
    · There are no free `x`s or `y`s under `λz` in `rename x y M`
    · There are no free `x`s under `λz` in `bvUR x z (rename x y M)`
    · There are no free `y`s under `λz` in `bvUR x z (rename x y M)`
    · There are no free `x`s under `λz` in `rename y x (bvUR x z (rename x y M))`
    · `x ∉ (bvUR x z (rename x y M)).bvar`
    · `x ∉ (rename y x (bvUR x z (rename x y M))).bvar`
    · Hence, there are no `x`s under `λz` in `rename y x (bvUR x z (rename x y M))`
    · Hence, `rename y x (bvUR x z (rename x y M)) =α bvUR z x (rename y x (bvUR x z (rename x y M)))`
    · Thus, `λy. rename x y M =α λx. bvUR z x (rename y x (bvUR x z (rename x y M)))`
  -/
  private theorem AlphaStep_rename'_reversed_lemma {M x y} : noFUnder y x M → z ∉ avar M ∧ z ≠ x ∧ z ≠ y →
    .lam y (rename x y M) =α .lam x (bvUR z x (rename y x (bvUR x z (rename x y M)))) := by
    intro hyxFM hz
    cases Classical.em (x = y)
    case inl heqxy => rw [heqxy, rename_refl, rename_refl, bvUR_revert hz.left]; exact AlphaEquiv.refl
    case inr hnexy =>
      have hzFMBM : z ∉ M.fvar ∧ z ∉ M.bvar := notin_avar.mp hz.left
      have hzARM : z ∉ (rename x y M).avar := rename_avar_neq_notin_then_notin hz.right.right hz.left
      have tr₁ : rename x y M =α bvUR x z (rename x y M) := bvUR_equiv_if_noall hzARM
      have hxFRM : x ∉ fvar (rename x y M) := rename_fvar_neq_notin hnexy
      have hxABRM : x ∉ avar (bvUR x z (rename x y M)) := by
        rw [mem_avar]; intro hx; cases hx
        case inl hx => exact hxFRM (bvUR_fvar_upper hx)
        case inr hx => have hx' := bvUR_bvar_upper hx; simp [Ne.symm hz.right.left] at hx'
      have tr₂ : .lam y (bvUR x z (rename x y M)) =α .lam x (rename y x (bvUR x z (rename x y M))) :=
        AlphaEquiv.step (.rename hxABRM (Rename_rename_if_noall (Or.inl hxABRM)))
      have hyxRM : noFUnder y x (rename x y M) := noFUnder_merge_by_rename noFUnder_refl hyxFM
      have hyzRM : noFUnder y z (rename x y M) :=
        noFUnder_merge_by_rename (nobind_implies_noFUnder hzFMBM.right) (nobind_implies_noFUnder hzFMBM.right)
      have hxzBRM : noFUnder x z (bvUR x z (rename x y M)) :=
        noFUnder_merge_by_bvUR noFUnder_refl (nofree_implies_noFUnder hxFRM)
      have hyzBRM : noFUnder y z (bvUR x z (rename x y M)) :=
        noFUnder_merge_by_bvUR hyxRM hyzRM
      have hxzRBRM : noFUnder x z (rename y x (bvUR x z (rename x y M))) :=
        noFUnder_merge_by_rename hyzBRM hxzBRM
      have hxBBR : x ∉ bvar (rename y x (bvUR x z (rename x y M))) := by
        rw [rename_bvar]; apply bvUR_bvar_neq_notin (Ne.symm hz.right.left)
      have hxzURBRM : noUnder x z (rename y x (bvUR x z (rename x y M))) :=
        nobind_and_noFUnder_implies_noUnder hxBBR hxzRBRM
      have tr₃ : rename y x (bvUR x z (rename x y M)) =α bvUR z x (rename y x (bvUR x z (rename x y M))) :=
        bvUR_equiv_if_noUnder hxzURBRM
      exact AlphaEquiv.trans (.lam tr₁) (.trans tr₂ (.lam tr₃))

  theorem AlphaStep.symm {M N} : M →α N → N =α M := by
    intro h; induction h
    case rename M' N' x y hy hr =>
      have ⟨z, hz⟩ := List.exists_string_not_in (x :: y :: avar M')
      rw [List.mem_cons, List.mem_cons, not_or, not_or] at hz
      have hz' : z ∉ avar M' ∧ z ≠ x ∧ z ≠ y := by simp [hz]
      have hN' : N' = Λ.rename x y M' := Rename_eq_rename hr
      have hzARM : z ∉ (Λ.rename x y M').avar := by
        rw [mem_avar, not_or, rename_bvar]; apply And.intro ?zf ?zv
        case zf =>
          intro h; have h' := Or.resolve_right (rename_fvar_upper h) hz'.right.right
          rw [mem_avar, not_or] at hz'
          exact hz'.left.left h'.left
        case zv =>
          rw [mem_avar, not_or] at hz'; exact hz'.left.right
      have hM' : M' = bvUR z x (Λ.rename y x (bvUR x z (Λ.rename x y M'))) := by
        rw [bvUR_revert_after_rename hzARM]; apply Rename_rename_revert; apply Rename_implies_rename hr
      have hnoF : noFUnder y x M' := by
        apply nofree_implies_noFUnder; rw [mem_avar, not_or] at hy; exact hy.left
      rw [hM', hN']
      exact AlphaStep_rename'_reversed_lemma hnoF hz'
    case app₁ M N L _ IH => exact AlphaEquiv.app₁ IH
    case app₂ M N L _ IH => exact AlphaEquiv.app₂ IH
    case lam M N x _ IH => exact AlphaEquiv.lam IH

  theorem AlphaEquiv.symm {M N} : M =α N → N =α M := by
    intro h; induction h
    case refl P => exact AlphaEquiv.refl
    case step M' N' IH => exact AlphaStep.symm IH
    case trans M' N' P' _ _ HNM HPN => exact AlphaEquiv.trans HPN HNM

  theorem AlphaEquiv.symm' {M N} : M =α N ↔ N =α M := Iff.intro AlphaEquiv.symm AlphaEquiv.symm

  theorem AlphaEquiv.subst_left {M N P} : M =α N → (M =α P ↔ N =α P) :=
    fun hMN => Iff.intro (fun hMP => .trans (.symm hMN) hMP) (fun hNP => .trans hMN hNP)

  theorem AlphaEquiv.subst_right {M N P} : M =α N → (P =α M ↔ P =α N) :=
    fun hMN => Iff.intro (fun hPM => .trans hPM hMN) (fun hPN => .trans hPN (.symm hMN))

  theorem AlphaStep.rename_forward {M N M' N' x y} : M →α N → (M -[ x ⇒ y ]- M') → (N -[ x ⇒ y ]- N') → M' =α N' := by
    intro hMN; induction hMN generalizing M' N' <;> intro hM' hN'
    case rename P Q z w hw hr =>
      cases hM'
      case lam₁ h =>
        cases hN'
        case lam₁ hrQ =>
          rw [Rename_same_implies_eq hr]; exact AlphaEquiv.refl
        case lam₂ Q' hnewx hnewy hrQ =>
          have hxQ : x ∉ fvar Q := Rename_fvar_neq_notin hr (Ne.symm hnewx)
          have hQQ' : Q = Q' := Rename_nofree_same hrQ hxQ
          rw [← hQQ']; exact AlphaEquiv.step (.rename hw hr)
      case lam₂ P' hnezx hnezy hrP =>
        cases hN'
        case lam₁ hy =>
          rw [mem_avar, not_or] at hw
          have hPP' : P = P' := Rename_nofree_same hrP hw.left
          rw [← hPP']; exact AlphaEquiv.rename' hr
        case lam₂ Q' hnewx hnewy hrQ =>
          have hr' : Rename z w P' Q' := Rename_square_forward hnezx hnewx hnezy hnewy hr hrP hrQ
          have hw' : w ∉ P'.avar := Rename_avar_neq_notin_then_notin hrP hnewy hw
          exact AlphaEquiv.step (.rename hw' hr')
    case app₁ M N L _ IH =>
      cases hM'
      case app M' L' HM' HL' =>
        cases hN'
        case app N' L'' HN' HL'' =>
          rw [Rename_unique HL' HL'']
          exact AlphaEquiv.app (IH HM' HN') AlphaEquiv.refl
    case app₂ M N L _ IH =>
      cases hM'
      case app L' M' hL' hM' =>
        cases hN'
        case app L'' N' hL'' hN' =>
          rw [Rename_unique hL' hL'']
          exact AlphaEquiv.app AlphaEquiv.refl (IH hM' hN')
    case lam P Q z hPQ IH =>
      cases hM'
      case lam₁ hyP =>
        cases hN'
        case lam₁ => exact AlphaEquiv.lam (.step hPQ)
        case lam₂ => contradiction
      case lam₂ P' hnezx hnezy hPP' =>
        cases hN'
        case lam₁ => contradiction
        case lam₂ Q' _ _ hQQ' => exact AlphaEquiv.lam (IH hPP' hQQ')

  /-
    The `refl` case is easy, and the `step` case follows from `AlphaStep.rename_forward`
    For the `trans` case, we have
    · `M =α P, P =α N`
    · The induction hypotheses for `M =α P` and `P =α N`
    And we want to show that, given string `x` and `y`,
    · `∀ M' N', (M -[ x → y ]- M') → (N -[ x → y ]- N') → M' =α N'`

    First, we know that there exists `z` such that `z ∉ avar M ∧ z ∉ avar N ∧ z ∉ avar P ∧ z ≠ x`,
    therefore `M -[ x → z ]- M'', P -[ x → z ]- P'', N -[ x → z ]- N''`, and by induction
    hypothesis we have `M'' =α N''`, hence `vxchg y z M'' =α vxchg y z N''`.
    Note that we have
      `vxchg y z M'' = vxchg y z (rename x z M) = rename x y (vxchg y z M)`
      `  = rename x y (rename y z (bvUR y z M)) = rename x y (bvUR y z (rename y z M))`
      `  = rename x y (bvUR y z M) = bvUR y z (rename x y M)`,
    provided that `y ≠ z` (which implies `y ∉ fvar M`); similarly,
      `vxchg y z N'' = bvUR y z (rename x y N)`.
    Finally, `bvUR_if_noUnder` shows that
      `rename x y M =α bvUR y z (rename x y M)`
    and
      `rename x y N =α bvUR y z (rename x y N)`
    Therefore, `rename x z M =α rename x z N`
  -/
  theorem AlphaEquiv.rename_forward {M N M' N' x y} : M =α N → (M -[ x ⇒ y ]- M') → (N -[ x ⇒ y ]- N') → M' =α N' := by
    intro h; induction h generalizing M' N' x y
    case refl M => intro hM hN; rw [Rename_unique hM hN]; exact AlphaEquiv.refl
    case step M N HMN => intro hM hN; exact AlphaStep.rename_forward HMN hM hN
    case trans M P N HMP HPN IHMP IHPN =>
      intro hM hN
      cases Classical.em (x = y)
      case inl heqxy =>
        cases heqxy; rw [← Rename_same_implies_eq hM, ← Rename_same_implies_eq hN]
        exact AlphaEquiv.trans HMP HPN
      case inr hnexy =>
        have hyFM : y ∉ fvar M := Or.resolve_right (Rename_exists_then_nofree hM) (Ne.symm hnexy)
        have hyFN : y ∉ fvar N := Or.resolve_right (Rename_exists_then_nofree hN) (Ne.symm hnexy)
        have ⟨z, hz⟩ := List.exists_string_not_in (x :: (avar M ++ avar P ++ avar N))
        simp only [List.mem_cons, List.mem_append, not_or] at hz
        have ⟨hnezx, ⟨⟨hzM, hzP⟩, hzN⟩⟩ := hz; clear hz
        have hrM := Rename_rename_if_noall (x:=x) (Or.inl hzM)
        have hrP := Rename_rename_if_noall (x:=x) (Or.inl hzP)
        have hrN := Rename_rename_if_noall (x:=x) (Or.inl hzN)
        have hrMN : rename x z M =α rename x z N := AlphaEquiv.trans (IHMP hrM hrP) (IHPN hrP hrN)
        have hrexMN : Λ.vxchg y z (rename x z M) =α Λ.vxchg y z (rename x z N) := AlphaEquiv.vxchg.mp hrMN
        have hbrMN : bvUR y z M' =α bvUR y z N' := by
          rw [Rename_eq_rename hM, Rename_eq_rename hN]
          simp only [vxchg_rename, sxchg₂, sxchg₃ hnexy (Ne.symm hnezx)] at hrexMN
          rw [noall_vxchg_eq_avUR₂ hzM, noall_vxchg_eq_avUR₂ hzN] at hrexMN
          rw [rename_bvUR_eq_bvUR_rename_α, rename_bvUR_eq_bvUR_rename_α] at hrexMN
          rw [rename_nofree_same hyFM, rename_nofree_same hyFN] at hrexMN
          rw [← rename_bvUR_eq_bvUR_rename_γ (Rename_implies_noFUnder hM) (Ne.symm hnezx)]
          rw [← rename_bvUR_eq_bvUR_rename_γ (Rename_implies_noFUnder hN) (Ne.symm hnezx)]
          exact hrexMN
        cases Classical.em (y = z)
        case inl heqyz => cases heqyz; simp only [bvUR_refl] at hbrMN; exact hbrMN
        case inr hneyz =>
          have hzM' : z ∉ avar M' := Rename_avar_neq_notin_then_notin hM (Ne.symm hneyz) hzM
          have hzN' : z ∉ avar N' := Rename_avar_neq_notin_then_notin hN (Ne.symm hneyz) hzN
          have heqBM' : M' =α bvUR y z M' := bvUR_equiv_if_noUnder (noall_implies_noUnder hzM')
          have heqBN' : N' =α bvUR y z N' := bvUR_equiv_if_noUnder (noall_implies_noUnder hzN')
          exact AlphaEquiv.trans heqBM' (AlphaEquiv.trans hbrMN (AlphaEquiv.symm heqBN'))

  /- Use `Rename_revert_by_bvUR` to revert the direction of `Rename`,
        then use `AlphaEquiv.rename_forward` -/
  theorem AlphaEquiv.rename_backward {M N M' N' x y} : M' =α N' → (M -[ x ⇒ y ]- M') → (N -[ x ⇒ y ]- N') → M =α N := by
    intro h hrM hrN
    have ⟨z, hz⟩ := List.exists_string_not_in (x :: y :: (avar M ++ avar N))
    simp only [List.mem_cons, List.mem_append, not_or] at hz
    have ⟨hnezx, hnezy, hzM, hzN⟩ := hz; clear hz
    have hrM' := Rename_revert_by_bvUR hrM hnezx
    have hrN' := Rename_revert_by_bvUR hrN hnezx
    have hzM' : z ∉ M'.avar := Rename_avar_neq_notin_then_notin hrM hnezy hzM
    have hzN' : z ∉ N'.avar := Rename_avar_neq_notin_then_notin hrN hnezy hzN
    have hbM' : M' =α bvUR x z M' := bvUR_equiv_if_noall hzM'
    have hbN' : N' =α bvUR x z N' := bvUR_equiv_if_noall hzN'
    have hbM'N' : bvUR x z M' =α bvUR x z N' := AlphaEquiv.trans (.symm hbM') (.trans h hbN')
    have hbMN : bvUR x z M =α bvUR x z N := AlphaEquiv.rename_forward hbM'N' hrM' hrN'
    have hbM : M =α bvUR x z M := bvUR_equiv_if_noall hzM
    have hbN : N =α bvUR x z N := bvUR_equiv_if_noall hzN
    exact AlphaEquiv.trans hbM (.trans hbMN (.symm hbN))

  theorem AlphaEquiv.var_iff_left {M x} : .v x =α M ↔ M = .v x :=
    Iff.intro AlphaEquiv.struct_var_left (fun h => h ▸ AlphaEquiv.refl)

  theorem AlphaEquiv.var_iff_right {M x} : M =α .v x ↔ M = .v x :=
    Iff.intro AlphaEquiv.struct_var_right (fun h => h ▸ AlphaEquiv.refl)

  theorem AlphaEquiv.app_destruct {M₁ N₁ M₂ N₂} : M₁ @@ M₂ =α N₁ @@ N₂ → M₁ =α N₁ ∧ M₂ =α N₂ := by
    generalize hM : M₁ @@ M₂ = M, hN : N₁ @@ N₂ = N
    intro h; revert hM hN
    induction h generalizing M₁ M₂ N₁ N₂ <;> intro hM hN <;> cases hM <;> cases hN
    case refl => exact And.intro .refl .refl
    case step h =>
      cases h
      case app₁ h => exact And.intro (.step h) .refl
      case app₂ h => exact And.intro .refl (.step h)
    case trans hM IHM hN IHN =>
      have ⟨P₁, P₂, hP⟩ := AlphaEquiv.struct_app_left hM; cases hP
      have IHM' := IHM rfl rfl; have IHN' := IHN rfl rfl
      exact And.intro (.trans IHM'.left IHN'.left) (.trans IHM'.right IHN'.right)

  theorem AlphaEquiv.app_iff {M₁ M₂ N₁ N₂} : M₁ @@ N₁ =α M₂ @@ N₂ ↔ M₁ =α M₂ ∧ N₁ =α N₂ :=
    Iff.intro AlphaEquiv.app_destruct (fun ⟨hM, hN⟩ => AlphaEquiv.app hM hN)

  private theorem AlphaEquiv_lam_destruct_lemma {M N x y} : .lam x M =α .lam y N →
    ∃ (l : List String), ∀ z ∉ l, rename x z M =α rename y z N := by
    generalize hU : Λ.lam x M = U, hV : Λ.lam y N = V
    intro h; revert hU hV
    induction h generalizing M N x y <;> intro hU hV
    case refl U => cases hU; cases hV; exists []; intro z _; exact AlphaEquiv.refl
    case step U V hUV =>
      cases hU; cases hV; cases hUV
      case rename hy hr =>
        exists y :: avar M; intro z hz; rw [List.mem_cons, not_or] at hz
        have ⟨hnezy, hzM⟩ := hz; clear hz
        have hzN : z ∉ avar N := Rename_avar_neq_notin_then_notin hr hnezy hzM
        have hNrN : Rename y z N (rename y z N) := Rename_rename_if_noall (Or.inl hzN)
        have hMrN := Rename_trans hr hNrN
        rw [Rename_eq_rename hMrN]; exact AlphaEquiv.refl
      case lam hr =>
        exists avar M ++ avar N; intro z hz; rw [List.mem_append, not_or] at hz
        have hrM : Rename x z M (rename x z M) := Rename_rename_if_noall (Or.inl hz.left)
        have hrN : Rename x z N (rename x z N) := Rename_rename_if_noall (Or.inl hz.right)
        exact AlphaEquiv.rename_forward (.step hr) hrM hrN
    case trans U W V hUW hWV IHU IHV =>
      cases hU; cases hV
      have ⟨W, w, hW⟩ := AlphaEquiv.struct_lam_left hUW; cases hW
      have ⟨lU, hU⟩ := IHU rfl rfl; have ⟨lV, hV⟩ := IHV rfl rfl
      exists lU ++ lV; intro z hz; rw [List.mem_append, not_or] at hz
      exact AlphaEquiv.trans (hU _ hz.left) (hV _ hz.right)

  theorem AlphaEquiv.lam_destruct {M N x y} : .lam x M =α .lam y N →
    ∀ {w M₁ M₂ N₁ N₂}, M =α M₁ → N =α N₁ → (M₁ -[ x ⇒ w ]- M₂) → (N₁ -[ y ⇒ w ]- N₂) → M₂ =α N₂ := by
    intro h
    have ⟨l, hl⟩ := AlphaEquiv_lam_destruct_lemma h
    have ⟨z, hz⟩ := List.exists_string_not_in (avar M ++ avar N ++ l)
    simp only [List.mem_append, not_or] at hz
    have ⟨⟨hzM, hzN⟩, hzl⟩ := hz
    have hr := hl z hzl; clear l h hl hz hzl
    intro w M₁ M₂ N₁ N₂ hMM₁ hNN₁ hrM₁M₂ hrN₁N₂
    have ⟨u, hu⟩ := List.exists_string_not_in (
      avar M ++ avar N ++ avar M₁ ++ avar N₁ ++
      avar M₂ ++ avar N₂ ++ avar (rename x z M) ++ avar (rename y z N))
    simp only [List.mem_append, not_or] at hu
    have ⟨⟨⟨⟨⟨⟨⟨huM, huN⟩, huM₁⟩, huN₁⟩, huM₂⟩, huN₂⟩, huMxz⟩, huNyz⟩ := hu; clear hu
    have ⟨Mxu, hMxu⟩ := Rename_exists_if_noall (x:=x) (Or.inl huM)
    have ⟨Nyu, hNyu⟩ := Rename_exists_if_noall (x:=y) (Or.inl huN)
    have hr' : Mxu =α Nyu := by
      have ⟨Mxu', hMxu'⟩ := Rename_exists_if_noall (x:=z) (Or.inl huMxz)
      have ⟨Nyu', hNyu'⟩ := Rename_exists_if_noall (x:=z) (Or.inl huNyz)
      have hMxu'Nyu' : Mxu' =α Nyu' := AlphaEquiv.rename_forward hr hMxu' hNyu'
      have hMxu'' : Rename x u M Mxu' := Rename_trans (Rename_rename_if_noall (Or.inl hzM)) hMxu'
      have hNyu'' : Rename y u N Nyu' := Rename_trans (Rename_rename_if_noall (Or.inl hzN)) hNyu'
      rw [Rename_unique hMxu hMxu'', Rename_unique hNyu hNyu'']; exact hMxu'Nyu'
    clear hzM hzN huMxz huNyz hr z
    have ⟨M₁xu, hM₁xu⟩ := Rename_exists_if_noall (x:=x) (Or.inl huM₁)
    have ⟨N₁yu, hN₁yu⟩ := Rename_exists_if_noall (x:=y) (Or.inl huN₁)
    have hMM₁xu : Mxu =α M₁xu := AlphaEquiv.rename_forward hMM₁ hMxu hM₁xu
    have hNN₁yu : Nyu =α N₁yu := AlphaEquiv.rename_forward hNN₁ hNyu hN₁yu
    have hM₁N₁ : M₁xu =α N₁yu := AlphaEquiv.trans (.symm hMM₁xu) (.trans hr' hNN₁yu)
    have ⟨M₂wu, hM₂wu⟩ := Rename_exists_if_noall (x:=w) (Or.inl huM₂)
    have ⟨N₂wu, hN₂wu⟩ := Rename_exists_if_noall (x:=w) (Or.inl huN₂)
    have hrM₁M₂wu : Rename x u M₁ M₂wu := Rename_trans hrM₁M₂ hM₂wu
    have hrN₁N₂wu : Rename y u N₁ N₂wu := Rename_trans hrN₁N₂ hN₂wu
    cases Rename_unique hM₁xu hrM₁M₂wu
    cases Rename_unique hN₁yu hrN₁N₂wu
    exact AlphaEquiv.rename_backward hM₁N₁ hM₂wu hN₂wu

  theorem AlphaEquiv.lam_eq_destruct {M N x} : .lam x M =α .lam x N → M =α N :=
    fun h => AlphaEquiv.lam_destruct h (w:=x) .refl .refl Rename_refl Rename_refl

  theorem AlphaEquiv.lam_eq_iff {M N x} : .lam x M =α .lam x N ↔ M =α N :=
    Iff.intro AlphaEquiv.lam_eq_destruct AlphaEquiv.lam

  theorem AlphaEquiv.lam_var_eq__lam_var_iff {x y z} : .lam x (.v x) =α .lam y (.v z) ↔ y = z := by
    rw [AlphaEquiv.subst_left (.rename' (@Rename.v₁ x y))]
    rw [AlphaEquiv.lam_eq_iff, AlphaEquiv.var_iff_left]
    suffices symm : z = y ↔ y = z by simp [symm]
    exact Iff.intro Eq.symm Eq.symm

  theorem AlphaEquiv.lam_var__lam_var_eq_iff {x y z} : .lam x (.v y) =α .lam z (.v z) ↔ x = y := by
    rw [AlphaEquiv.symm', AlphaEquiv.lam_var_eq__lam_var_iff]

  theorem AlphaEquiv.lam_var__lam_var_iff {x y z w} : .lam x (.v y) =α .lam z (.v w) ↔
    ((x = y ∧ z = w) ∨ (y = w ∧ (x ≠ y ∧ z ≠ w))) := by
    cases Classical.em (x = y ∨ z = w)
    case inl heq =>
      cases heq
      case inl heqxy => cases heqxy; rw [AlphaEquiv.lam_var_eq__lam_var_iff]; simp
      case inr heqzw => cases heqzw; rw [AlphaEquiv.lam_var__lam_var_eq_iff]; simp
    case inr hne =>
      rw [not_or] at hne
      have ⟨u, hu⟩ := List.exists_string_not_in [y, w]
      simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hu
      rw [AlphaEquiv.subst_left (.rename' (.v₂ (Ne.symm hne.left) (Ne.symm hu.left)))]
      rw [AlphaEquiv.subst_right (.rename' (.v₂ (Ne.symm hne.right) (Ne.symm hu.right)))]
      rw [AlphaEquiv.lam_eq_iff, AlphaEquiv.var_iff_left]
      suffices symm : w = y ↔ y = w by simp [hne, symm]
      exact Iff.intro Eq.symm Eq.symm

  theorem AlphaEquiv.lam_var__lam_iff {M x y z} : .lam x (.v y) =α .lam z M ↔ (x = y ∧ M = .v z) ∨ (M = .v y ∧ (x ≠ y ∧ z ≠ y)) := by
    apply Iff.intro <;> intro h
    case mp =>
      have hstr := AlphaEquiv.structEq h; rw [structEq_lam_iff] at hstr
      have ⟨w, hw⟩ := structEq_var_left hstr; cases hw
      rw [AlphaEquiv.lam_var__lam_var_iff] at h; cases h
      case inl h => simp [*]
      case inr h => cases h.left <;> simp [h]
    case mpr =>
      cases h
      case inl h => cases h.left; cases h.right; exact AlphaEquiv.rename' .v₁
      case inr h => cases h.left; exact AlphaEquiv.rename' (.v₂ (Ne.symm h.right.left) (Ne.symm h.right.right))

  theorem AlphaEquiv.lam__lam_var_iff {M x y z} : .lam z M =α .lam x (.v y) ↔ (x = y ∧ M = .v z) ∨ (M = .v y ∧ (x ≠ y ∧ z ≠ y)) := by
    rw [AlphaEquiv.symm']; exact AlphaEquiv.lam_var__lam_iff

  theorem AlphaEquiv.lam_iff_Rename {M N M₁ N₁ M₂ N₂ x y z} :
    M =α M₁ → N =α N₁ → (M₁ -[ x ⇒ z ]- M₂) → (N₁ -[ y ⇒ z ]- N₂) → (.lam x M =α .lam y N ↔ M₂ =α N₂) := by
    intro hMM₁ hNN₁ hM₁M₂ hN₁N₂; apply Iff.intro
    case mp => intro hMN; exact AlphaEquiv.lam_destruct hMN hMM₁ hNN₁ hM₁M₂ hN₁N₂
    case mpr =>
      intro hM₂N₂
      have hM₁N₁ : .lam x M₁ =α .lam y N₁ := AlphaEquiv.trans (.rename' hM₁M₂) (.trans (.lam hM₂N₂) (.symm (.rename' hN₁N₂)))
      exact AlphaEquiv.trans (.lam hMM₁) (.trans hM₁N₁ (.symm (.lam hNN₁)))

  theorem AlphaEquiv.lam_iff_rename {M N x y z} : z ∉ avar M ∧ z ∉ avar N → (.lam x M =α .lam y N ↔ rename x z M =α rename y z N) := by
    intro hz
    have hrM : M -[ x ⇒ z ]- (rename x z M) := Rename_rename_if_noall (Or.inl hz.left)
    have hrN : N -[ y ⇒ z ]- (rename y z N) := Rename_rename_if_noall (Or.inl hz.right)
    exact AlphaEquiv.lam_iff_Rename .refl .refl hrM hrN

  theorem AlphaEquiv.lam_nofree_left {M N x y} : x ∉ fvar M → .lam x M =α .lam y N → M =α N := by
    intro hxM hMN
    cases Classical.em (x = y)
    case inl heqxy => cases heqxy; rw [AlphaEquiv.lam_eq_iff] at hMN; exact hMN
    case inr hnexy =>
      have ⟨w, hw⟩ := List.exists_string_not_in (avar M ++ avar N)
      simp only [List.mem_append, not_or] at hw
      rw [AlphaEquiv.lam_iff_rename hw, rename_nofree_same hxM] at hMN
      have hr : N -[ y ⇒ w ]- rename y w N := Rename_rename_if_noall (Or.inl hw.right)
      have hy : y ∉ fvar N := by
        intro hy; have hwN := (Rename_fvar_in hr hy w).mpr (Or.inr rfl)
        rw [← AlphaEquiv.fvar_eq_fvar hMN] at hwN; exact notin_avar_notin_fvar hw.left hwN
      rw [rename_nofree_same hy] at hMN; exact hMN

  theorem AlphaEquiv.lam_nofree_right {M N x y} : y ∉ fvar N → .lam x M =α .lam y N → M =α N := by
    intro hy hequiv; exact AlphaEquiv.symm (AlphaEquiv.lam_nofree_left hy (.symm hequiv))

  theorem AlphaEquiv.lam_nofree_iff {M N x y} : x ∉ fvar M ∧ y ∉ fvar N → (.lam x M =α .lam y N ↔ M =α N) := by
    intro hxy; apply Iff.intro (AlphaEquiv.lam_nofree_left hxy.left); intro hequiv
    have ⟨w, hw⟩ := List.exists_string_not_in (avar M ++ avar N)
    simp only [List.mem_append, not_or] at hw
    rw [AlphaEquiv.lam_iff_rename hw, rename_nofree_same hxy.left, rename_nofree_same hxy.right]
    exact hequiv

  theorem AlphaEquiv.lam_nofree_iff_left {M N x y} : x ∉ fvar M ∧ y ∉ fvar M → (.lam x M =α .lam y N ↔ M =α N) := by
    intro ⟨hxM, hyM⟩; apply Iff.intro (AlphaEquiv.lam_nofree_left hxM); intro hequiv
    have hyN : y ∉ N.fvar := by rw [← AlphaEquiv.fvar_eq_fvar hequiv]; exact hyM
    exact (AlphaEquiv.lam_nofree_iff ⟨hxM, hyN⟩).mpr hequiv

  theorem AlphaEquiv.lam_nofree_iff_right {M N x y} : x ∉ fvar N ∧ y ∉ fvar N → (.lam x M =α .lam y N ↔ M =α N) := by
    intro h; (conv => enter [1]; rw [AlphaEquiv.symm']); (conv => enter [2]; rw [AlphaEquiv.symm'])
    exact AlphaEquiv.lam_nofree_iff_left h.symm

  theorem AlphaEquiv.lam_nofree_left_nofree {M N x y} : x ∉ fvar M → .lam x M =α .lam y N → y ∉ fvar N := by
    intro hx hequiv hy
    have ⟨w, hw⟩ := List.exists_string_not_in (avar M ++ avar N);
    simp only [List.mem_append, not_or] at hw
    rw [AlphaEquiv.lam_iff_rename hw] at hequiv
    have hr₁ : Rename x w M _ := Rename_rename_if_noall (Or.inl hw.left)
    have hr₂ : Rename y w N _ := Rename_rename_if_noall (Or.inl hw.right)
    have hw' : w ∈ fvar (rename y w N) := by rw [Rename_fvar_in hr₂ hy]; exact Or.inr rfl
    rw [← AlphaEquiv.fvar_eq_fvar hequiv] at hw'
    rw [Rename_fvar_notin hr₁ hx] at hw'; exact notin_avar_notin_fvar hw.left hw'

  theorem AlphaEquiv.lam_nofree_right_nofree {M N x y} : y ∉ fvar N → .lam x M =α .lam y N → x ∉ fvar M := by
    intro hy hequiv; exact AlphaEquiv.lam_nofree_left_nofree hy (AlphaEquiv.symm hequiv)

  theorem AlphaEquiv.lam_nofree_equiv_nofree {M N x y} : .lam x M =α .lam y N → (x ∉ fvar M ↔ y ∉ fvar N) :=
    fun h => Iff.intro (fun h' => AlphaEquiv.lam_nofree_left_nofree h' h) (fun h' => AlphaEquiv.lam_nofree_right_nofree h' h)

  theorem AlphaEquiv.lam_free_equiv_free {M N x y} : .lam x M =α .lam y N → (x ∈ fvar M ↔ y ∈ fvar N) := by
    intro h; have h' := AlphaEquiv.lam_nofree_equiv_nofree h
    rw [Logic.not_iff_not_iff_iff] at h'; exact h'

  theorem AlphaEquiv.lam_app_perm {M₁ M₂ N₁ N₂ x y} : .lam x (M₁ @@ N₁) =α .lam y (M₂ @@ N₂) ↔ .lam x M₁ =α .lam y M₂ ∧ .lam x N₁ =α .lam y N₂ := by
    have ⟨z, hz⟩ := List.exists_string_not_in ((avar M₁ ++ avar N₁) ++ (avar M₂ ++ avar N₂))
    simp only [List.mem_append, not_or] at hz
    have hz₁ : z ∉ avar (M₁ @@ N₁) := by rw [mem_avar_app_iff]; simp [hz]
    have hz₂ : z ∉ avar (M₂ @@ N₂) := by rw [mem_avar_app_iff]; simp [hz]
    rw [AlphaEquiv.lam_iff_rename (And.intro hz₁ hz₂)]
    rw [AlphaEquiv.lam_iff_rename (And.intro hz.left.left hz.right.left)]
    rw [AlphaEquiv.lam_iff_rename (And.intro hz.left.right hz.right.right)]
    simp only [rename, AlphaEquiv.app_iff]

  set_option linter.unusedVariables false

  theorem AlphaEquiv.lam_lam_perm {M N x y z w} : x ≠ y ∧ z ≠ w →
    (.lam x (.lam y M) =α .lam z (.lam w N) ↔ .lam y (.lam x M) =α (.lam w (.lam z N))) := by
    intro hne
    have ⟨p, hp⟩ := List.exists_string_not_in (x :: y :: z :: w :: (avar M ++ avar N))
    simp only [List.mem_cons, List.mem_append, not_or] at hp
    have ⟨hnepx, hnepy, hnepz, hnepw, hpM, hpN⟩ := hp; clear hp
    have ⟨q, hq⟩ := List.exists_string_not_in (p :: x :: y :: z :: w :: (avar M ++ avar N))
    simp only [List.mem_cons, List.mem_append, not_or] at hq
    have ⟨hneqp, hneqx, hneqy, hneqz, hneqw, hqM, hqN⟩ := hq; clear hq
    have hpyM : p ∉ avar (.lam y M) := by rw [mem_avar_lam_iff]; simp [hpM, hnepy]
    have hpwN : p ∉ avar (.lam w N) := by rw [mem_avar_lam_iff]; simp [hpN, hnepw]
    have hqxM : q ∉ avar (.lam x M) := by rw [mem_avar_lam_iff]; simp [hqM, hneqx]
    have hqzN : q ∉ avar (.lam z N) := by rw [mem_avar_lam_iff]; simp [hqN, hneqz]
    have hqxpM : q ∉ avar (rename x p M) := rename_avar_neq_notin_then_notin hneqp hqM
    have hqzpN : q ∉ avar (rename z p N) := rename_avar_neq_notin_then_notin hneqp hqN
    have hpyqM : p ∉ avar (rename y q M) := rename_avar_neq_notin_then_notin (Ne.symm hneqp) hpM
    have hpwqN : p ∉ avar (rename w q N) := rename_avar_neq_notin_then_notin (Ne.symm hneqp) hpN
    conv => enter [1]; rw [AlphaEquiv.lam_iff_rename (.intro hpyM hpwN)]
    conv => enter [2]; rw [AlphaEquiv.lam_iff_rename (.intro hqxM hqzN)]
    simp only [rename, hne.left, Ne.symm hne.left, hne.right, Ne.symm hne.right, if_true, if_false]
    rw [AlphaEquiv.lam_iff_rename (.intro hqxpM hqzpN), AlphaEquiv.lam_iff_rename (.intro hpyqM hpwqN)]
    have hrxpM : Rename x p M _ := Rename_rename_if_noall (Or.inl hpM)
    have hrzpN : Rename z p N _ := Rename_rename_if_noall (Or.inl hpN)
    have hryqM : Rename y q M _ := Rename_rename_if_noall (Or.inl hqM)
    have hrwqN : Rename w q N _ := Rename_rename_if_noall (Or.inl hqN)
    have hryqxpM : Rename y q _ _ := Rename_rename_if_noall (Or.inl hqxpM)
    have hrxpyqM : Rename x p _ _ := Rename_rename_if_noall (Or.inl hpyqM)
    have hrwqzpN : Rename w q _ _ := Rename_rename_if_noall (Or.inl hqzpN)
    have hrzpwqN : Rename z p _ _ := Rename_rename_if_noall (Or.inl hpwqN)
    have hrxpyqM' := Rename_square_forward hne.left hnepy (Ne.symm hneqx) (Ne.symm hneqp) hrxpM hryqM hryqxpM
    have hrzpwqN' := Rename_square_forward hne.right hnepw (Ne.symm hneqz) (Ne.symm hneqp) hrzpN hrwqN hrwqzpN
    rw [Rename_unique hrxpyqM hrxpyqM', Rename_unique hrzpwqN hrzpwqN']

end Alpha

def subst (x : String) (N : Λ) : Λ → Λ
| .v y => if y = x then N else .v y
| .app P Q => subst x N P @@ subst x N Q
| .lam y M => if y = x then .lam y M else
  let z := List.find_string_not_in (x :: (avar M ++ avar N))
  .lam z (subst x N (rename y z M))
termination_by M => size M
decreasing_by
  all_goals simp_wf
  · exact size_app_lt_left
  · exact size_app_lt_right
  · rw [rename_size_eq]; exact size_lam_lt

section Substitution

  theorem subst_var_eq {M x} : subst x M (.v x) = M := by simp [subst]

  theorem subst_var_eq' {M x y} : y = x → subst x M (.v y) = M := by intro h; rw [h]; simp [subst]

  theorem subst_var_neq {M x y} : y ≠ x → subst x M (.v y) = .v y := by
    intro hneyx; simp only [subst, hneyx, if_false]

  theorem subst_lam_eq {M N x} : subst x N (.lam x M) = .lam x M := by simp [subst]

  theorem subst_lam₁ {M N x y} : ∃ z, z = List.find_string_not_in (x :: (avar M ++ avar N)) ∧
    subst x N (.lam y M) = if y = x then .lam y M else .lam z (subst x N (rename y z M)) := by
    exists (x :: (M.avar ++ N.avar)).find_string_not_in; apply And.intro rfl; rw [subst]

  theorem subst_lam₂ {M N x y} : ∃ z, z ∉ avar M ∧ z ∉ avar N ∧ z ≠ x ∧
    subst x N (.lam y M) = if y = x then .lam y M else .lam z (subst x N (rename y z M)) := by
    have ⟨z, hz, heq⟩ := @subst_lam₁ M N x y
    have hz' : z ∉ x :: (M.avar ++ N.avar) := by
      rw [hz]; apply List.find_string_not_in_not_in
    simp only [List.mem_cons, List.mem_append, not_or] at hz'
    exists z; apply And.intro _ (And.intro _ (And.intro _ heq)) <;> simp [hz']

  theorem subst_lam₃ {M N x y} : ∃ z M',
    M' = rename y z M ∧ .lam y M =α .lam z M' ∧
    z ∉ avar M ∧ z ∉ avar N ∧ z ≠ x ∧
    subst x N (.lam y M) = if y = x then .lam y M else .lam z (subst x N M') := by
    have ⟨z, hzM, hzN, hnezx, heq⟩ := @subst_lam₂ M N x y
    exists z, rename y z M
    apply And.intro rfl (And.intro _ (And.intro hzM (And.intro hzN (And.intro hnezx heq))))
    have hr : Rename y z M (rename y z M) := Rename_rename_if_noall (Or.inl hzM)
    exact AlphaEquiv.trans (AlphaEquiv.rename' hr) .refl

  theorem subst_var_structEq {M x y} : M =ₛ subst x (.v y) M := by
    generalize hm : size M = m
    induction m using Nat.strongInductionOn generalizing M
    case ind n IH =>
      cases hm; cases M
      case v z => cases Classical.em (z = x) <;> simp [subst, structEq, struct, *]
      case app M N =>
        rw [subst]; exact structEq_app_iff.mpr ⟨IH _ size_app_lt_left rfl, IH _ size_app_lt_right rfl⟩
      case lam z M =>
        have ⟨w, _, hsubst⟩ := @subst_lam₁ M (.v y) x z; rw [hsubst]
        have hsize : size (rename z w M) < size (.lam z M) := by rw [rename_size_eq]; exact size_lam_lt
        cases Classical.em (z = x)
        case inl heqzx => simp only [heqzx, if_true]; exact structEq_refl
        case inr hnezx =>
          simp only [hnezx, if_false]; rw [structEq_lam_iff]
          apply structEq_trans rename_structEq (IH _ hsize rfl)

  theorem subst_nofree_same {M N x} : x ∉ fvar M → M =α subst x N M := by
    generalize hm : size M = m
    induction m using Nat.strongInductionOn generalizing M <;> intro hx
    case ind n IH =>
      cases M
      case v y =>
        simp only [mem_fvar_var_iff] at hx
        simp only [subst, Ne.symm hx, if_false]
        exact AlphaEquiv.refl
      case app P Q =>
        cases hm
        rw [mem_fvar_app_iff, not_or] at hx
        rw [subst]
        have IHP := IH _ size_app_lt_left rfl
        have IHQ := IH _ size_app_lt_right rfl
        exact AlphaEquiv.app (IHP hx.left) (IHQ hx.right)
      case lam z M =>
        rw [notin_fvar_lam_iff] at hx
        have ⟨w, M', defM', hMM', _, _, hnewx, hsubst⟩ := @subst_lam₃ M N x z
        rw [hsubst]; clear hsubst
        cases Classical.em (z = x)
        case inl heqzx => cases heqzx; simp only [if_true]; exact AlphaEquiv.refl
        case inr hnezx =>
          simp only [hnezx, if_false]
          have sizeM' : size M' < n := by
            have sizelm' := AlphaEquiv.size_eq hMM'; simp only [size] at sizelm'
            rw [← Nat.add_right_cancel sizelm', ← hm]; exact size_lam_lt
          have hxM : x ∉ fvar M := Or.resolve_right hx (Ne.symm hnezx)
          have hxM' : x ∉ fvar M' := by
            rw [defM']; apply rename_fvar_neq_notin_then_notin (Ne.symm hnewx) hxM
          have IHM' := IH _ sizeM' rfl hxM'
          exact AlphaEquiv.trans hMM' (.lam IHM')

  set_option linter.unusedVariables false

  theorem subst_refl {M x} : M =α subst x (.v x) M := by
    generalize hm : M.size = m
    induction m using Nat.strongInductionOn generalizing M
    case ind m IH =>
      cases hm
      cases M
      case v y =>
        cases Classical.em (y = x)
        case inl heqzx => cases heqzx; simp only [subst, if_true]; exact AlphaEquiv.refl
        case inr hnezx => simp only [subst, hnezx, if_false]; exact AlphaEquiv.refl
      case app M N => rw [subst]; exact AlphaEquiv.app (IH _ size_app_lt_left rfl) (IH _ size_app_lt_right rfl)
      case lam y M =>
        cases Classical.em (y = x)
        case inl heqyx =>
          cases heqyx; rw [subst_lam_eq]; exact AlphaEquiv.refl
        case inr hneyx =>
          have ⟨z, M', hr, hequiv, hzM, hzN, hnezx, hsubst⟩ := @subst_lam₃ M (.v x) x y
          simp only [hsubst, hneyx, if_false]
          have hsize : M'.size < (lam y M).size := by rw [hr, rename_size_eq]; exact size_lam_lt
          exact AlphaEquiv.trans hequiv (.lam (IH _ hsize rfl))

  theorem subst_fvar {M N x} :
    (x ∈ fvar M → (∀ y, (y ∈ fvar (subst x N M)) ↔ ((y ∈ fvar M ∧ y ≠ x) ∨ y ∈ fvar N))) ∧
    (x ∉ fvar M → (∀ y, (y ∈ fvar (subst x N M)) ↔ (y ∈ fvar M))) := by
    generalize hm : M.size = m;
    induction m using Nat.strongInductionOn generalizing M <;> cases hm
    case ind IH =>
      have IH' := fun {P} h => IH (size P) h rfl; clear IH
      cases M
      case v z =>
        simp only [mem_fvar_var_iff, subst]
        apply And.intro <;> intro h y
        case left => cases h; simp
        case right => simp [Ne.symm h, if_false, fvar]
      case app P Q =>
        have IHP := IH' size_app_lt_left
        have IHQ := IH' size_app_lt_right
        simp only [mem_fvar_app_iff, subst]; apply And.intro <;> intro hx y
        case left =>
          cases hx
          case inl hxP =>
            rw [IHP.left hxP]
            cases Classical.em (x ∈ Q.fvar)
            case inl hxQ =>
              rw [IHQ.left hxQ]
              rw [← or_or_distrib_right, ← or_and_right]
            case inr hxQ =>
              rw [IHQ.right hxQ]
              suffices s₁ : (y ∈ P.fvar ∧ y ≠ x ∨ y ∈ Q.fvar) ↔ ((y ∈ P.fvar ∨ y ∈ Q.fvar) ∧ y ≠ x) by
                conv => enter [1]; rw [or_assoc]; enter [2]; rw [or_comm]
                conv => enter [1]; rw [← or_assoc]
                rw [Logic.or_iff_or_iff_not_imp_right]; intro _; assumption
              suffices s₂ : (y ∈ Q.fvar) ↔ (y ∈ Q.fvar ∧ y ≠ x) by
                conv => enter [2]; rw [or_and_right]
                rw [Logic.or_iff_or_iff_not_imp_left]; intro _; assumption
              apply Iff.symm; rw [and_iff_left_iff_imp]
              exact fun hzQ heq => hxQ (heq ▸ hzQ)
          case inr hxQ =>
            rw [IHQ.left hxQ]
            cases Classical.em (x ∈ P.fvar)
            case inl hxP =>
              rw [IHP.left hxP]
              rw [← or_or_distrib_right, ← or_and_right]
            case inr hxP =>
              rw [IHP.right hxP]
              suffices s₁ : (y ∈ P.fvar ∨ y ∈ Q.fvar ∧ y ≠ x) ↔ ((y ∈ P.fvar ∨ y ∈ Q.fvar) ∧ y ≠ x) by
                conv => enter [1]; rw [← or_assoc]
                rw [Logic.or_iff_or_iff_not_imp_right]; intro _; exact s₁
              suffices s₂ : (y ∈ P.fvar) ↔ (y ∈ P.fvar ∧ y ≠ x) by
                conv => enter [2]; rw [or_and_right]
                rw [Logic.or_iff_or_iff_not_imp_right]; intro _; exact s₂
              apply Iff.symm; rw [and_iff_left_iff_imp]
              exact fun hzP heq => hxP (heq ▸ hzP)
        case right =>
          rw [not_or] at hx
          rw [IHP.right hx.left, IHQ.right hx.right]
      case lam z M =>
        have ⟨w, M', defM', hMM', hwM, hwN, hnewx, hsubst'⟩ := @subst_lam₃ M N x z
        have hr : Rename z w M M' := by rw [defM']; exact Rename_rename_if_noall (Or.inl hwM)
        have hsize : size M' < size (.lam z M) := by rw [defM', rename_size_eq]; exact size_lam_lt
        have IHM := IH' hsize; clear IH'
        rw [hsubst']; clear hsubst'
        have hyif₁ : ∀ {y}, y ∈ fvar M → y ≠ w := by
          intro y h heqyw; cases heqyw; exact notin_avar_notin_fvar hwM h
        have hyif₂ : ∀ {y}, y ∈ M.fvar ∧ y ≠ z → y ∈ M'.fvar := by
          intro y h; exact Rename_fvar_neq_in hr _ h.right h.left
        apply And.intro <;> intro h y
        case left =>
          rw [mem_fvar_lam_iff] at h
          cases Classical.em (z = x)
          case inl heqzx => cases heqzx; simp at h
          case inr hnezx =>
            simp only [hnezx, if_false, mem_fvar_lam_iff]
            have hxM' : x ∈ fvar M' := Rename_fvar_neq_in hr _ (Ne.symm hnezx) h.left
            rw [IHM.left hxM']; apply Iff.intro
            case mp =>
              intro ⟨hy, hneyw⟩; cases hy
              case inl hy =>
                apply Or.inl (And.intro _ hy.right)
                exact Or.resolve_right (Rename_fvar_upper hr hy.left) hneyw
              case inr hy => exact Or.inr hy
            case mpr =>
              intro hy; cases hy
              case inl hy =>
                have hneyw : y ≠ w := hyif₁ hy.left.left
                exact And.intro (Or.inl (And.intro (hyif₂ hy.left) hy.right)) hneyw
              case inr hy =>
                have hneyw : y ≠ w := by intro heqyw; cases heqyw; exact notin_avar_notin_fvar hwN hy
                exact And.intro (Or.inr hy) hneyw
        case right =>
          rw [notin_fvar_lam_iff] at h
          cases Classical.em (z = x)
          case inl heqzx => cases heqzx; simp [if_true, mem_fvar_lam_iff]
          case inr hnezx =>
            have hxM : x ∉ fvar M := Or.resolve_right h (Ne.symm hnezx); clear h
            have hxM' : x ∉ fvar M' := Rename_fvar_neq_notin_then_notin hr (Ne.symm hnewx) hxM
            simp only [hnezx, if_false, mem_fvar_lam_iff];
            rw [IHM.right hxM']; apply Iff.intro
            case mp =>
              intro ⟨hy, hneyw⟩
              exact Or.resolve_right (Rename_fvar_upper hr hy) hneyw
            case mpr =>
              intro hy; exact And.intro (hyif₂ hy) (hyif₁ hy.left)

  theorem subst_fvar_in {M N x} : x ∈ fvar M → ∀ y, (y ∈ fvar (subst x N M)) ↔ ((y ∈ fvar M ∧ y ≠ x) ∨ y ∈ fvar N) :=
    subst_fvar.left

  theorem subst_fvar_notin {M N x} : x ∉ fvar M → ∀ y, (y ∈ fvar (subst x N M)) ↔ (y ∈ fvar M) :=
    subst_fvar.right

  theorem subst_fvar_upper {M N x y} : y ∈ fvar (subst x N M) → (y ∈ fvar M ∧ y ≠ x) ∨ y ∈ fvar N := by
    intro hy; cases Classical.em (x ∈ fvar M)
    case inl hx => rw [subst_fvar_in hx] at hy; exact hy
    case inr hx =>
      rw [subst_fvar_notin hx] at hy; apply Or.inl (And.intro hy _)
      intro heqxy; cases heqxy; exact hx hy

  theorem subst_fvar_neq_in {M N x y} : y ≠ x → y ∈ fvar M → y ∈ fvar (subst x N M) := by
    intro hneyx hyM
    cases Classical.em (x ∈ fvar M)
    case inl hx => rw [subst_fvar_in hx]; simp [*]
    case inr hx => rw [subst_fvar_notin hx]; exact hyM

  theorem subst_fvar_notin_notin_then_notin {M N x y} : y ∉ fvar M → y ∉ fvar N → y ∉ fvar (subst x N M) := by
    intro hyM hyN h; have h' := subst_fvar_upper h; simp [hyM, hyN] at h'

  theorem subst_fvar_notin_notin {M N x} : x ∉ fvar N → x ∉ fvar (subst x N M) := by
    intro hxN hx; have hx' := subst_fvar_upper hx; simp [hxN] at hx'

  /-
    The `lam` case requires us to prove
      `λ x z. M =α λ y w. N ↔ λ w. N =α subst x (v y) (λ z. M)`
    For the `z ≠ x ∧ z ≠ y` case, this is equivalent to
      `λ x z. M =α λ y w. N ↔ λ w. N =α λ u. subst x (v y) M'`
    where `M' = rename x u M` for some `u ∉ avar M ∧ u ≠ y`
    Let `π := subst x (v y) M'`, then `λ x. M' =α λ y. π`, hence
      `λ w. N =α λ u. π` iff `λ y w. N =α λ y u. π` iff
      `λ w y. N =α λ u y. π` iff `λ w y. N =α λ u x. M'` iff
      `λ y w. N =α λ x u. M'` iff `λ y w. N =α λ x z. M`
  -/
  private theorem AlphaEquiv_lam_iff_subst_lemma {M N x y} : y ∉ fvar M ∨ y = x → (.lam x M =α .lam y N ↔ N =α subst x (.v y) M) := by
    generalize hm : size M = m
    induction m using Nat.strongInductionOn generalizing M N x y <;> cases hm
    case ind IH =>
      have IH' := fun {M N x y} h => @IH (size M) h M N x y rfl; clear IH
      intro hy; cases M
      case v z =>
        rw [mem_fvar_var_iff] at hy
        rw [AlphaEquiv.lam_var__lam_iff, subst]
        cases Classical.em (z = x)
        case inl heqzx => cases heqzx; simp [if_true, AlphaEquiv.var_iff_right, true_and]
        case inr hnezx =>
          simp only [hnezx, if_false, AlphaEquiv.var_iff_right]; apply Iff.intro
          case mp => intro hequiv; exact Or.elim hequiv (fun h => by simp [h] at hnezx) (fun h => by simp [h])
          case mpr =>
            intro h; cases h; cases hy
            case inl hneyz => simp [Ne.symm hnezx, hneyz]
            case inr heqyz => cases heqyz; simp [Ne.symm hnezx]
      case app M₁ M₂ =>
        rw [subst]
        rw [mem_fvar_app_iff, not_or, and_or_right] at hy
        have hL : Λ.lam x (M₁ @@ M₂) =α Λ.lam y N → ∃ N₁ N₂, N = N₁ @@ N₂ := by
          intro h; have hstr := AlphaEquiv.structEq h
          rw [structEq_lam_iff] at hstr; have ⟨N₁, N₂, hN⟩ := structEq_app_left hstr
          exists N₁, N₂; simp [hN]
        have hR : N =α subst x (v y) M₁ @@ subst x (v y) M₂ → ∃ N₁ N₂, N = N₁ @@ N₂ := by
          intro h; have ⟨N₁, N₂, hN⟩ := AlphaEquiv.struct_app_right h
          exists N₁, N₂
        apply Logic.iff_relax' hL hR; intro ⟨N₁, N₂, hN⟩; cases hN; clear hL hR
        rw [AlphaEquiv.lam_app_perm, AlphaEquiv.app_iff]
        rw [← IH' size_app_lt_left hy.left, ← IH' size_app_lt_right hy.right]
      case lam z M =>
        revert N
        suffices h : ∀ w N, lam x (lam z M) =α lam y (lam w N) ↔ lam w N =α subst x (v y) (lam z M) by
          intro N
          have hL : Λ.lam x (Λ.lam z M) =α Λ.lam y N → N =ₛ .lam z M := by
            intro h; have h' := AlphaEquiv.structEq h; rw [structEq_lam_iff] at h'; exact structEq_symm h'
          have hR : N =α subst x (v y) (Λ.lam z M) → N =ₛ .lam z M := fun h =>
            structEq_trans (AlphaEquiv.structEq h) (structEq_symm subst_var_structEq)
          apply Logic.iff_relax' hL hR; clear hL hR; intro hstr
          have ⟨N, w, ⟨heq, hseq⟩⟩ := structEq_lam_right hstr; cases heq; clear hstr hseq
          apply h
        intro w N
        cases Classical.em (y = x ∨ z = x)
        case inl hyz =>
          cases hyz
          case inl heqyx =>
            cases heqyx; rw [AlphaEquiv.lam_eq_iff, AlphaEquiv.subst_right (.symm subst_refl)]; exact AlphaEquiv.symm'
          case inr heqzx =>
            conv => enter [2]; rw [AlphaEquiv.symm']
            cases heqzx; rw [subst_lam_eq]; cases hy
            case inl hyM => rw [AlphaEquiv.lam_nofree_iff_left ⟨by simp [mem_fvar_lam_iff], hyM⟩]
            case inr heqxy => cases heqxy; exact AlphaEquiv.lam_eq_iff
        case inr hyz =>
          rw [not_or] at hyz; have ⟨hneyx, hnezx⟩ := hyz; clear hyz
          have hyxM := Or.resolve_right hy hneyx; clear hy
          have ⟨u, M', hr, hMM', huM, huN, hneux, hsubst⟩ := @subst_lam₃ M (v y) x z
          simp only [hsubst, hnezx, if_false]; clear hsubst
          rw [mem_avar_var_iff] at huN
          have hy : y ∉ fvar M' :=
            by rw [AlphaEquiv.fvar_eq_fvar hMM', notin_fvar_lam_iff] at hyxM; exact Or.resolve_right hyxM (Ne.symm huN)
          generalize hπ : subst x (v y) M' = π
          have hsize : size M' < size (.lam z M) := by rw [hr, rename_size_eq]; exact size_lam_lt
          have hπM' := (IH' (x:=x) hsize (Or.inl hy)).mpr (AlphaEquiv.of_eq (Eq.symm hπ)); clear hsize
          cases Classical.em (y = w)
          case inl heqyw =>
            conv => enter [2]; rw [AlphaEquiv.symm']
            cases heqyw
            have hL : Λ.lam x (Λ.lam z M) =α Λ.lam y (Λ.lam y N) → x ∉ fvar M := by
              intro hequiv; have hxzm := AlphaEquiv.lam_nofree_right_nofree (by simp [mem_fvar_lam_iff]) hequiv
              rw [notin_fvar_lam_iff] at hxzm; exact Or.resolve_right hxzm (Ne.symm hnezx)
            have hx'Myπ : x ∈ fvar M' → y ∈ fvar π := by
              intro hxM'; rw [← hπ]; rw [subst_fvar_in hxM', mem_fvar_var_iff]; simp
            have hR : Λ.lam u π =α Λ.lam y N → x ∉ fvar M := by
              intro hequiv
              have hxM' : x ∉ fvar (.lam z M) := by
                rw [AlphaEquiv.fvar_eq_fvar hMM', notin_fvar_lam_iff]; apply Or.inl
                intro hxM'; have hyuπ : y ∈ fvar (.lam u π) := by rw [mem_fvar_lam_iff]; exact ⟨hx'Myπ hxM', Ne.symm huN⟩
                rw [AlphaEquiv.fvar_eq_fvar hequiv] at hyuπ; simp [mem_fvar_lam_iff] at hyuπ
              rw [notin_fvar_lam_iff] at hxM'; exact Or.resolve_right hxM' (Ne.symm hnezx)
            apply Logic.iff_relax' hL hR; clear hL hR; intro hxM
            have hxM' : x ∉ fvar M' := by intro h; rw [hr] at h; have h' := rename_fvar_upper h; simp [hxM, Ne.symm hneux] at h'
            have hM'π : M' =α π := AlphaEquiv.lam_nofree_left hxM' hπM'
            have hxzM : x ∉ fvar (.lam z M) := by simp [mem_fvar_lam_iff, hxM]
            have hyyN : y ∉ fvar (.lam y N) := by simp [mem_fvar_lam_iff]
            rw [← AlphaEquiv.subst_left (.lam hM'π), AlphaEquiv.subst_left (.symm hMM')]
            rw [AlphaEquiv.lam_nofree_iff ⟨hxzM, hyyN⟩]
          case inr hneyw =>
            conv =>
              enter [2]; rw [AlphaEquiv.symm']
              rw [← AlphaEquiv.lam_eq_iff (x:=y), AlphaEquiv.lam_lam_perm ⟨Ne.symm huN, hneyw⟩]
              rw [AlphaEquiv.subst_left (.lam hπM'.symm)]
              rw [AlphaEquiv.lam_lam_perm ⟨hneux, Ne.symm hneyw⟩]
              rw [AlphaEquiv.subst_left (.lam hMM'.symm)]

  /--
    This is a complete characterization of `α` equivalence of terms that begin with `λ`
  -/
  theorem AlphaEquiv.lam_iff_subst {M N x y} : .lam x M =α .lam y N ↔ ((y ∉ fvar M ∨ y = x) ∧ N =α subst x (.v y) M) := by
    apply Iff.intro
    case mp =>
      intro h
      have hy : y ∉ fvar (.lam x M) := by rw [AlphaEquiv.fvar_eq_fvar h]; simp [mem_fvar_lam_iff]
      rw [notin_fvar_lam_iff] at hy
      exact And.intro hy ((AlphaEquiv_lam_iff_subst_lemma hy).mp h)
    case mpr =>
      intro ⟨hy, hequiv⟩; exact (AlphaEquiv_lam_iff_subst_lemma hy).mpr hequiv

  theorem AlphaEquiv.lam_subst_subst {M N x y z} :
    .lam x M =α .lam y N → z ∉ fvar M ∧ z ∉ fvar N → subst x (.v z) M =α subst y (.v z) N := by
    intro hequiv hz
    have hzxM : .lam x M =α .lam z (subst x (.v z) M) := AlphaEquiv.lam_iff_subst.mpr ⟨Or.inl hz.left, .refl⟩
    have hzyN : .lam y N =α .lam z (subst y (.v z) N) := AlphaEquiv.lam_iff_subst.mpr ⟨Or.inl hz.right, .refl⟩
    exact AlphaEquiv.lam_eq_iff.mp (.trans (.symm hzxM) (.trans hequiv hzyN))

  /-
    The `v` and `app` cases are easy.
    For the `lam` case, we want to show that
    · `x ≠ z, y ≠ z`
    · `λ x. P₁ =α λ y. P₂`
    · `λ x u. Q₁ =α λ y w. Q₂`
    implies
      `λ x. subst z P₁ (λ u. Q₁) =α λ y. subst z P₂ (λ w. Q₂)`
    First of all, ignoring the cases where some variables are
    equal, there exists `u', Q₁', w', Q₂'` such that
    · `λ u. Q₁ =α λ u'. Q₁'`
    · `λ w. Q₂ =α λ w'. Q₂'`
    · `u' ≠ z ∧ u' ∉ avar P₁ ∧ u' ∉ avar Q₁`
    · `w' ≠ z ∧ w' ∉ avar P₂ ∧ w' ∉ avar Q₂`
    · `subst z P₁ (λ u. Q₁) =α λ u'. subst z P₁ Q₁'`
    · `subst z P₂ (λ w. Q₂) =α λ w'. subst z P₂ Q₂'`
    Hence we only need to show that
      `λ x u'. subst z P₁ Q₁'' =α λ y w'. subst z P₂ Q₂''`
    Note that there exists `ρ` such that
      `(ρ ≠ x ∧ ρ ≠ y ∧ ρ ≠ z) ∧ (ρ ∉ avar P₁ ∧ ρ ∉ avar P₂) ∧ (ρ ∉ avar Q₁' ∧ ρ ∉ avar Q₂')`
    Let `Q₁' -[ u' ⇒ ρ ]- Q₁'', Q₂' -[ w' ⇒ ρ ]- Q₂''`, then
      `λ u'. Q₁' =α λ ρ. Q₁'', λ w'. Q₂' =α λ ρ. Q₂''`
    Note that `λ u'. P₁ =α λ ρ. P₁, λ w'. P₂ =α λ ρ. P₂` because
    `u' ∉ fvar P₁, ρ ∉ fvar P₁, w' ∉ fvar P₂, ρ ∉ fvar P₂`, hence, by induction hypothesis,
      `λ u'. subst z P₁ Q₁' =α λ ρ. subst z P₁ Q₁''`
      `λ w'. subst z P₂ Q₂' =α λ ρ. subst z P₂ Q₂''`
    Hence we only need to show that
      `λ x ρ. subst z P₁ Q₁'' =α λ y ρ. subst z P₂ Q₂''`
    This is true iff `λ ρ x. subst z P₁ Q₁'' =α λ ρ y. subst z P₂ Q₂''`
    which is true iff `λ x. subst z P₁ Q₁'' =α λ y. subst z P₂ Q₂'' (*)`
    Note that `λ u. Q₁ =α λ ρ. Q₁'', λ w. Q₂ =α λ ρ. Q₂''`, hence
      `λ x ρ. Q₁'' =α λ x u. Q₁ =α λ y w. Q₂ =α λ y ρ. Q₂''`
    Hence `λ ρ x. Q₁'' =α λ ρ y. Q₂''`, hence `λ x. Q₁'' =α λ y. Q₂''`
    By induction hypothesis, `(*)` is true
  -/
  theorem subst_lamChange_comm_diff {P₁ P₂ Q₁ Q₂ x y z} :
    x ≠ z ∧ y ≠ z → .lam x P₁ =α .lam y P₂ ∧ .lam x Q₁ =α .lam y Q₂ →
    .lam x (subst z P₁ Q₁) =α .lam y (subst z P₂ Q₂) := by
    generalize hq : Q₁.size = q
    induction q using Nat.strongInductionOn generalizing P₁ P₂ Q₁ Q₂ x y z <;> cases hq
    case ind IH =>
      have IH' := fun {P₁ P₂ Q₁' Q₂' x y z} h => @IH (size Q₁') h P₁ P₂ Q₁' Q₂' x y z rfl; clear IH
      intro ⟨hnexz, hneyz⟩ ⟨hP₁P₂, hQ₁Q₂⟩
      have hstr := AlphaEquiv.structEq hQ₁Q₂; rw [structEq_lam_iff] at hstr
      cases Q₁
      case v w =>
        have hQ₁Q₂' := AlphaEquiv.lam_var__lam_iff.mp hQ₁Q₂; cases hQ₁Q₂'
        case inl hQ₁Q₂' =>
          cases hQ₁Q₂'.left; cases hQ₁Q₂'.right
          simp only [subst, hnexz, hneyz, if_false]; exact AlphaEquiv.rename' .v₁
        case inr hQ₁Q₂' =>
          cases hQ₁Q₂'.left; cases Classical.em (w = z)
          case inl heqwz => cases heqwz; simp only [subst, if_true]; exact hP₁P₂
          case inr hnewz => simp only [subst, hnewz, if_false]; exact hQ₁Q₂
      case app Q₁₁ Q₁₂ =>
        have ⟨Q₂₁, Q₂₂, hQ₂⟩ := structEq_app_left hstr; cases hQ₂.left; clear hQ₂
        rw [AlphaEquiv.lam_app_perm] at hQ₁Q₂
        simp only [subst, AlphaEquiv.lam_app_perm]
        exact And.intro
          (IH' size_app_lt_left ⟨hnexz, hneyz⟩ ⟨hP₁P₂, hQ₁Q₂.left⟩)
          (IH' size_app_lt_right ⟨hnexz, hneyz⟩ ⟨hP₁P₂, hQ₁Q₂.right⟩)
      case lam u Q₁ =>
        have ⟨Q₂, w, hQ₂⟩ := structEq_lam_left hstr; cases hQ₂.left; clear hQ₂
        have ⟨u', Q₁', hr₁, hQ₁Q₁', hu'Q₁, hu'P₁, hneu'z, hsubst₁⟩ := @subst_lam₃ Q₁ P₁ z u
        have ⟨w', Q₂', hr₂, hQ₂Q₂', hw'Q₂, hw'P₂, hnew'z, hsubst₂⟩ := @subst_lam₃ Q₂ P₂ z w
        have hsize₁₂ : size Q₁ = size Q₂ := Nat.add_right_cancel (m:=2) (AlphaEquiv.size_eq hQ₁Q₂)
        have hsizeQ₁ : size Q₁ < size (.lam u Q₁) := size_lam_lt
        have hsizeQ₂ : size Q₂ < size (.lam u Q₁) := by rw [← hsize₁₂]; exact size_lam_lt
        have hsizeQ₁' : size Q₁' < size (.lam u Q₁) := by rw [hr₁, rename_size_eq]; exact size_lam_lt
        have hsizeQ₂' : size Q₂' < size (.lam u Q₁) := by rw [hr₂, rename_size_eq, ← hsize₁₂]; exact size_lam_lt
        cases Classical.em (u = z ∨ w = z)
        case inl huwz =>
          have huz₁ : u = z → z ∉ fvar (.lam w Q₂) := by
            intro hequz; cases hequz
            have hz₁' : z ∉ fvar (.lam y (.lam w Q₂)) := by
              rw [← AlphaEquiv.fvar_eq_fvar hQ₁Q₂]; simp [mem_fvar_lam_iff]
            rw [notin_fvar_lam_iff] at hz₁'; exact Or.resolve_right hz₁' (Ne.symm hneyz)
          have hwz₁ : w = z → z ∉ fvar (.lam u Q₁) := by
            intro heqwz; cases heqwz
            have hz₁' : z ∉ fvar (.lam x (.lam u Q₁)) := by
              rw [AlphaEquiv.fvar_eq_fvar hQ₁Q₂]; simp [mem_fvar_lam_iff]
            rw [notin_fvar_lam_iff] at hz₁'; exact Or.resolve_right hz₁' (Ne.symm hnexz)
          cases huwz
          case inl hequz =>
            rw [AlphaEquiv.subst_right (.lam (.symm (subst_nofree_same (huz₁ hequz))))]
            cases hequz; rw [subst_lam_eq]; exact hQ₁Q₂
          case inr heqwz =>
            rw [AlphaEquiv.subst_left (.lam (.symm (subst_nofree_same (hwz₁ heqwz))))]
            cases heqwz; rw [subst_lam_eq]; exact hQ₁Q₂
        case inr huwz =>
          rw [not_or] at huwz
          simp only [hsubst₁, hsubst₂, huwz, if_false]; clear hsubst₁ hsubst₂
          have ⟨ρ, hρ'⟩ := List.exists_string_not_in ([x, y, z] ++ ((avar P₁ ++ avar P₂) ++ (avar Q₁' ++ avar Q₂')))
          have hρ : (¬ρ = x ∧ ¬ρ = y ∧ ¬ρ = z) ∧ (¬ρ ∈ P₁.avar ∧ ¬ρ ∈ P₂.avar) ∧ (¬ρ ∈ Q₁'.avar ∧ ¬ρ ∈ Q₂'.avar) := by
            simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, not_or] at hρ'
            rw [not_false_eq_true, and_true] at hρ'; exact hρ'
          have ⟨hρxyz, hρP, hρQ⟩ := hρ; clear hρ hρ'
          have ⟨Q₁'', hQ₁''⟩ := @Rename_exists_if_noall Q₁' u' ρ (Or.inl hρQ.left)
          have ⟨Q₂'', hQ₂''⟩ := @Rename_exists_if_noall Q₂' w' ρ (Or.inl hρQ.right)
          have hsizeQ₁'' : size Q₁'' < size (.lam u Q₁) := by rw [← Rename_size_eq hQ₁'']; exact hsizeQ₁'
          have hsizeQ₂'' : size Q₂'' < size (.lam u Q₁) := by rw [← Rename_size_eq hQ₂'']; exact hsizeQ₂'
          have hQ₁'Q₁'' : .lam u' Q₁' =α .lam ρ Q₁'' := AlphaEquiv.rename' hQ₁''
          have hQ₂'Q₂'' : .lam w' Q₂' =α .lam ρ Q₂'' := AlphaEquiv.rename' hQ₂''
          suffices hequiv : .lam x (.lam ρ (subst z P₁ Q₁'')) =α .lam y (.lam ρ (subst z P₂ Q₂'')) by
            have hP₁ : .lam u' P₁ =α .lam ρ P₁ :=
              (AlphaEquiv.lam_nofree_iff ⟨notin_avar_notin_fvar hu'P₁, notin_avar_notin_fvar hρP.left⟩).mpr .refl
            have hP₂ : .lam w' P₂ =α .lam ρ P₂ :=
              (AlphaEquiv.lam_nofree_iff ⟨notin_avar_notin_fvar hw'P₂, notin_avar_notin_fvar hρP.right⟩).mpr .refl
            have hru'ρ : .lam u' (subst z P₁ Q₁') =α .lam ρ (subst z P₁ Q₁'') := IH' hsizeQ₁' ⟨hneu'z, hρxyz.right.right⟩ ⟨hP₁, hQ₁'Q₁''⟩
            have hrw'ρ : .lam w' (subst z P₂ Q₂') =α .lam ρ (subst z P₂ Q₂'') := IH' hsizeQ₂' ⟨hnew'z, hρxyz.right.right⟩ ⟨hP₂, hQ₂'Q₂''⟩
            rw [AlphaEquiv.subst_left (.lam hru'ρ), AlphaEquiv.subst_right (.lam hrw'ρ)]
            exact hequiv
          suffices hequiv : .lam x (subst z P₁ Q₁'') =α .lam y (subst z P₂ Q₂'') by
            rw [AlphaEquiv.lam_lam_perm ⟨Ne.symm hρxyz.left, Ne.symm hρxyz.right.left⟩]
            exact AlphaEquiv.lam_eq_iff.mpr hequiv
          have hQ₁Q₁'' : .lam u Q₁ =α .lam ρ Q₁'' := AlphaEquiv.trans hQ₁Q₁' hQ₁'Q₁''
          have hQ₂Q₂'' : .lam w Q₂ =α .lam ρ Q₂'' := AlphaEquiv.trans hQ₂Q₂' hQ₂'Q₂''
          have hρQ₁''Q₂'' : .lam ρ (.lam x Q₁'') =α .lam ρ (.lam y Q₂'') := by
            rw [AlphaEquiv.lam_lam_perm ⟨hρxyz.left, hρxyz.right.left⟩]
            exact AlphaEquiv.trans (.lam (.symm hQ₁Q₁'')) (.trans hQ₁Q₂ (.lam hQ₂Q₂''))
          have hQ₁''Q₂'' : .lam x Q₁'' =α .lam y Q₂'' := AlphaEquiv.lam_eq_iff.mp hρQ₁''Q₂''
          exact IH' hsizeQ₁'' ⟨hnexz, hneyz⟩ ⟨hP₁P₂, hQ₁''Q₂''⟩

  theorem subst_congrα {M N M' N' x} :
    M =α M' → N =α N' → subst x N M =α subst x N' M' := by
    intro hMM' hNN'
    have ⟨z, hz⟩ := List.exists_string_not_in [x]
    rw [List.mem_cons, List.mem_nil_iff, or_false] at hz
    exact AlphaEquiv.lam_eq_iff.mp (subst_lamChange_comm_diff ⟨hz, hz⟩ ⟨.lam hNN', .lam hMM'⟩)

  theorem subst_lam₄ {M M' N x y z} : x ≠ y → z ∉ fvar N ∧ z ≠ x → (.lam y M =α .lam z M') →
    subst x N (.lam y M) =α .lam z (subst x N M') := by
    intro hnexy hz hequiv
    have ⟨w, M₁, hr, hMM₁, hwM, hwN, hnewx, hsubst⟩ := @subst_lam₃ M N x y
    rw [hsubst]; clear hsubst
    simp only [Ne.symm hnexy, if_false]
    have hNN : .lam w N =α .lam z N := (AlphaEquiv.lam_nofree_iff ⟨notin_avar_notin_fvar hwN, hz.left⟩).mpr .refl
    have hMM' : .lam w M₁ =α .lam z M' := AlphaEquiv.trans (.symm hMM₁) hequiv
    exact subst_lamChange_comm_diff ⟨hnewx, hz.right⟩ ⟨hNN, hMM'⟩

  theorem subst_lamChange_comm_same {P₁ P₂ Q₁ Q₂ x y} :
    .lam x P₁ =α .lam y P₂ ∧ .lam x Q₁ =α .lam y Q₂ →
    .lam x (subst x P₁ Q₁) =α .lam y (subst y P₂ Q₂) := by
    generalize hq : Q₁.size = q
    induction q using Nat.strongInductionOn generalizing P₁ P₂ Q₁ Q₂ x y <;> cases hq
    case ind IH =>
      have IH' := fun {P₁ P₂ Q₁' Q₂ x y} h => @IH (size Q₁') h P₁ P₂ Q₁' Q₂ x y rfl; clear IH
      intro ⟨hP₁P₂, hQ₁Q₂⟩
      have hstr := AlphaEquiv.structEq hQ₁Q₂; rw [structEq_lam_iff] at hstr
      cases Q₁
      case v z =>
        have hQ₁Q₂' := AlphaEquiv.lam_var__lam_iff.mp hQ₁Q₂; cases hQ₁Q₂'
        case inl hQ₁Q₂' => cases hQ₁Q₂'.left; cases hQ₁Q₂'.right; simp only [subst, if_true]; exact hP₁P₂
        case inr hQ₁Q₂' =>
          have ⟨hQ₁, hnexz, hneyz⟩ := hQ₁Q₂'
          cases hQ₁Q₂'.left; simp only [subst, Ne.symm hnexz, Ne.symm hneyz, if_false]; exact hQ₁Q₂
      case app Q₁₁ Q₁₂ =>
        have ⟨Q₂₁, Q₂₂, hQ₂⟩ := structEq_app_left hstr; cases hQ₂.left; clear hQ₂
        rw [AlphaEquiv.lam_app_perm] at hQ₁Q₂
        simp only [subst, AlphaEquiv.lam_app_perm]
        exact And.intro
          (IH' size_app_lt_left ⟨hP₁P₂, hQ₁Q₂.left⟩)
          (IH' size_app_lt_right ⟨hP₁P₂, hQ₁Q₂.right⟩)
      case lam z Q₁ =>
        have ⟨Q₂, w, hQ₂⟩ := structEq_lam_left hstr; cases hQ₂.left; clear hQ₂
        have ⟨u, hu⟩ := List.exists_string_not_in (x :: y :: (fvar P₁ ++ (fvar P₂ ++ (avar Q₁ ++ avar Q₂))))
        simp only [List.mem_cons, List.mem_append, not_or] at hu
        have ⟨hneux, hneuy, huP₁, huP₂, huQ₁, huQ₂⟩ := hu; clear hu
        have ⟨Q₁', hQ₁'⟩ := @Rename_exists_if_noall Q₁ z u (Or.inl huQ₁)
        have ⟨Q₂', hQ₂'⟩ := @Rename_exists_if_noall Q₂ w u (Or.inl huQ₂)
        have hQ₁Q₁' := AlphaEquiv.rename' hQ₁'
        have hQ₂Q₂' := AlphaEquiv.rename' hQ₂'
        have hsizeQ₁ : size Q₁ < size (.lam z Q₁) := size_lam_lt
        have hsizeQ₁' : size Q₁' < size (.lam z Q₁) := by rw [← Rename_size_eq hQ₁']; exact hsizeQ₁
        have hiniff : x ∈ fvar (.lam z Q₁) ↔ y ∈ fvar (.lam w Q₂) := AlphaEquiv.lam_free_equiv_free hQ₁Q₂
        cases Classical.em (x ∈ fvar (.lam z Q₁))
        case inl hxzQ₁ =>
          have hywQ₂ : y ∈ fvar (.lam w Q₂) := hiniff.mp hxzQ₁
          rw [mem_fvar_lam_iff] at hxzQ₁ hywQ₂
          rw [AlphaEquiv.subst_left (.lam (subst_lam₄ hxzQ₁.right ⟨huP₁, hneux⟩ hQ₁Q₁'))]
          rw [AlphaEquiv.subst_right (.lam (subst_lam₄ hywQ₂.right ⟨huP₂, hneuy⟩ hQ₂Q₂'))]
          rw [AlphaEquiv.lam_lam_perm ⟨Ne.symm hneux, Ne.symm hneuy⟩, AlphaEquiv.lam_eq_iff]
          have hQ₁'Q₂' : .lam u (.lam x Q₁') =α .lam u (.lam y Q₂') := by
            rw [AlphaEquiv.lam_lam_perm ⟨hneux, hneuy⟩]
            rw [AlphaEquiv.subst_left (.lam (.symm hQ₁Q₁')), AlphaEquiv.subst_right (.lam (.symm hQ₂Q₂'))]
            exact hQ₁Q₂
          exact IH' hsizeQ₁' ⟨hP₁P₂, AlphaEquiv.lam_eq_iff.mp hQ₁'Q₂'⟩
        case inr hxzQ₁ =>
          have hywQ₂ : y ∉ fvar (.lam w Q₂) := fun h => hxzQ₁ (hiniff.mpr h)
          rw [AlphaEquiv.subst_left (.lam (.symm (subst_nofree_same hxzQ₁)))]
          rw [AlphaEquiv.subst_right (.lam (.symm (subst_nofree_same hywQ₂)))]
          exact hQ₁Q₂

  /-- Commutation between `subst` and change of `λ`, most general version -/
  theorem subst_lamChange_comm {P₁ P₂ Q₁ Q₂ x y z} :
    .lam x (.v z) =α .lam y (.v w) → .lam x P₁ =α .lam y P₂ ∧ .lam x Q₁ =α .lam y Q₂ →
    .lam x (subst z P₁ Q₁) =α .lam y (subst w P₂ Q₂) := by
    intro h; rw [AlphaEquiv.lam_var__lam_var_iff] at h; cases h
    case inl h => cases h.left; cases h.right; exact subst_lamChange_comm_same
    case inr h => cases h.left; exact subst_lamChange_comm_diff h.right

  /--
    Main result, Substitution Lemma: Given `x ∉ fvar L ∧ x ≠ y`,
      `subst y L (subst x N M) =α subst x (subst y L N) (subst y L M)`
  -/
  theorem substitution_lemma {M N L x y} : x ∉ fvar L ∧ x ≠ y →
    subst y L (subst x N M) =α subst x (subst y L N) (subst y L M) := by
    generalize hm : M.size = m
    induction m using Nat.strongInductionOn generalizing M N L x y; cases hm
    case ind IH =>
      have IH' := fun {M N L x y} h => @IH M.size h M N L x y rfl; clear IH
      intro ⟨hxL, hnexy⟩
      cases M
      case v z =>
        cases Classical.em (z = x ∨ z = y)
        case inl hz =>
          cases hz
          case inl heqzx =>
            cases heqzx; simp only [subst, hnexy, if_true, if_false]; exact AlphaEquiv.refl
          case inr heqzy =>
            cases heqzy; simp only [subst, Ne.symm hnexy, if_true, if_false]; exact subst_nofree_same hxL
        case inr hz =>
          rw [not_or] at hz; simp only [subst, hz, if_false]; exact AlphaEquiv.refl
      case app M₁ M₂ =>
        simp only [subst]
        exact AlphaEquiv.app (IH' size_app_lt_left ⟨hxL, hnexy⟩) (IH' size_app_lt_right ⟨hxL, hnexy⟩)
      case lam z M =>
        have ⟨w, hw⟩ := List.exists_string_not_in (x :: y :: (avar M ++ (fvar N ++ fvar L)))
        simp only [List.mem_append, List.mem_cons, not_or] at hw
        have ⟨hnewx, hnewy, hwM, hwN, hwL⟩ := hw; clear hw
        have hwNL : w ∉ fvar (subst y L N) := by
          intro h; have h' := subst_fvar_upper h; simp [hwN, hwL] at h'
        cases Classical.em (x = z)
        case inl heqxz =>
          cases heqxz; rw [subst_lam_eq]
          have hxLM : x ∉ fvar (subst y L (.lam x M)) := by
            intro h; have h' := subst_fvar_upper h; simp [mem_fvar_lam_iff, hxL] at h'
          exact subst_nofree_same hxLM
        case inr hnexz =>
          have ⟨M', hrMM'⟩ := @Rename_exists_if_noall M z w (Or.inl hwM)
          have hsize : M'.size < (lam z M).size := by rw [← Rename_size_eq hrMM']; exact size_lam_lt
          have hMM' : .lam z M =α .lam w M' := AlphaEquiv.rename' hrMM'
          have hsNM : subst x N (.lam z M) =α .lam w (subst x N M') := subst_lam₄ hnexz ⟨hwN, hnewx⟩ hMM'
          have hsLNM : subst y L (.lam w (subst x N M')) =α .lam w (subst y L (subst x N M')) :=
            subst_lam₄ (Ne.symm hnewy) ⟨hwL, hnewy⟩ .refl
          rw [AlphaEquiv.subst_left (subst_congrα hsNM .refl)]
          rw [AlphaEquiv.subst_left hsLNM]
          cases Classical.em (y = z)
          case inl heqyz =>
            cases heqyz; rw [subst_lam_eq]
            have hsLNM' : subst x (subst y L N) (.lam y M) =α .lam w (subst x (subst y L N) M') :=
              subst_lam₄ hnexy ⟨hwNL, hnewx⟩ hMM'
            rw [AlphaEquiv.subst_right hsLNM']
            have hyM' : y ∉ fvar M' := by
              intro h; have h' := Rename_fvar_upper hrMM' h; simp [Ne.symm hnewy] at h'
            have hM'M' : M' =α subst y L M' := subst_nofree_same hyM'
            apply AlphaEquiv.lam_eq_iff.mpr (.trans (IH' hsize ⟨hxL, hnexy⟩) (subst_congrα (.symm hM'M') .refl))
          case inr hneyz =>
            have hsLM : subst y L (.lam z M) =α .lam w (subst y L M') := subst_lam₄ hneyz ⟨hwL, hnewy⟩ hMM'
            rw [AlphaEquiv.subst_right (subst_congrα hsLM .refl)]
            have hsLNLM : subst x (subst y L N) (.lam w (subst y L M')) =α .lam w (subst x (subst y L N) (subst y L M')) :=
              subst_lam₄ (Ne.symm hnewx) ⟨hwNL, hnewx⟩ .refl
            rw [AlphaEquiv.subst_right hsLNLM]
            exact AlphaEquiv.lam_eq_iff.mpr (IH' hsize ⟨hxL, hnexy⟩)

  theorem subst_var_revert {M x y} : y ∉ fvar M ∨ y = x → subst y (.v x) (subst x (.v y) M) =α M := by
    intro hy
    cases Classical.em (y = x)
    case inl heqyx =>
      cases heqyx; rw [AlphaEquiv.subst_left (.symm subst_refl)]; exact AlphaEquiv.symm subst_refl
    case inr hneyx =>
      have hy' := hy.resolve_right hneyx; clear hy
      have hMM : .lam x M =α .lam y (subst x (.v y) M) := AlphaEquiv.lam_iff_subst.mpr ⟨Or.inl hy', .refl⟩
      have hMM' : .lam y (subst x (.v y) M) =α .lam x _ :=
        AlphaEquiv.lam_iff_subst.mpr ⟨Or.inl (subst_fvar_notin_notin (by simp [fvar, Ne.symm hneyx])), .refl⟩
      have hMM'' := AlphaEquiv.symm (.trans hMM hMM')
      exact AlphaEquiv.lam_eq_iff.mp hMM''

  /--
    For variables `x, y` and `Λ` term `M`, denote `subst x y M` as `Mˣʸ`, the theorem states that
      `(z ∉ fvar M ∧ z ∉ fvar M) ∨ y = z`
    implies
      `subst x N M =α subst z y (subst x Nʸᶻ M)`
  -/
  /-
    Proof sketch:
    · `x = z` and `y = z` case: Easy
    · `x ≠ z, x = y` case:
         `λ x. subst z x (subst x (Nˣᶻ) M)`
      `=α λ z. subst x Nˣᶻ M` (Requires `x ∉ fvar (subst x (Nˣᶻ) M) ∨ x = z`)
      `=α λ z. subst z Nˣᶻ (subst x z M)` (Substitution lemma, opposite direction)
      `=α λ x. subst x N M`
    · `x ≠ z, y ≠ z, x ≠ y` case:
         `subst z y (subst x Nʸᶻ M)`
      `=α subst x (subst z y Nʸᶻ) (subst z y M)`
      `=α subst x N M`
  -/
  theorem subst_rectify_outer {M N x y z} : (z ∉ fvar M ∧ z ∉ fvar N) ∨ z = y →
    subst x N M =α subst z (.v y) (subst x (subst y (.v z) N) M) := by
    intro hz
    cases Classical.em (x = z ∨ y = z)
    case inl hxyz =>
      cases Classical.em (y = z)
      case inl heqyz =>
        cases heqyz
        rw [AlphaEquiv.subst_right (.symm subst_refl)]
        rw [AlphaEquiv.subst_right (subst_congrα .refl (.symm subst_refl))]
        exact AlphaEquiv.refl
      case inr hnexy =>
        have heqxz : x = z := hxyz.resolve_right hnexy; cases heqxz; clear hxyz
        have hz' := Or.resolve_right hz (Ne.symm hnexy); clear hz
        rw [AlphaEquiv.subst_right (subst_congrα (.symm (subst_nofree_same hz'.left)) .refl)]
        rw [AlphaEquiv.subst_right (.symm (subst_nofree_same hz'.left))]
        exact AlphaEquiv.symm (subst_nofree_same hz'.left)
    case inr hxyz =>
      rw [not_or] at hxyz; have ⟨hnexz, hneyz⟩ := hxyz; clear hxyz
      have hz' := hz.resolve_right (Ne.symm hneyz); clear hz
      cases Classical.em (x = y)
      case inl heqxy =>
        cases heqxy
        have hMM : .lam x M =α .lam z (subst x (.v z) M) :=
          AlphaEquiv.lam_iff_subst.mpr ⟨Or.inl hz'.left, .refl⟩
        have hNN : .lam x N =α .lam z (subst x (.v z) N) :=
          AlphaEquiv.lam_iff_subst.mpr ⟨Or.inl hz'.right, .refl⟩
        have hxN : x ∉ fvar (subst x (v z) N) := subst_fvar_notin_notin (by simp [fvar, hnexz])
        have hxNM : x ∉ fvar (subst x (subst x (v z) N) M) := subst_fvar_notin_notin hxN
        suffices h : subst z (subst x (v z) N) (subst x (v z) M) =α subst x (subst x (v z) N) M by
          rw [← AlphaEquiv.lam_eq_iff (x:=x)]
          rw [AlphaEquiv.subst_right (.symm (AlphaEquiv.lam_iff_subst.mpr ⟨Or.inl hxNM, .refl⟩))]
          rw [AlphaEquiv.subst_left (subst_lamChange_comm (.rename' .v₁) ⟨hNN, hMM⟩)]
          rw [AlphaEquiv.lam_eq_iff]
          exact h
        have hsubst₁ : subst z (subst x (v z) N) M =α M := AlphaEquiv.symm (subst_nofree_same hz'.left)
        have hsubst₂ : subst z (subst x (v z) N) (v z) =α subst x (v z) N := by rw [subst_var_eq]; exact .refl
        exact AlphaEquiv.trans (substitution_lemma ⟨hxN, hnexz⟩) (subst_congrα hsubst₁ hsubst₂)
      case inr hnexy =>
        rw [AlphaEquiv.subst_right (substitution_lemma (by simp [mem_fvar_var_iff, hnexy, hnexz]))]
        have hrevN : subst z (.v y) (subst y (.v z) N) =α N := subst_var_revert (Or.inl hz'.right)
        have hrevM : M =α subst z (.v y) M := subst_nofree_same hz'.left
        exact subst_congrα hrevM (.symm hrevN)

  /-
    Proof sketch for the `y ≠ x` case:
    `   subst y N (subst x (.v y) M)`
    `=α subst z x (subst y Nˣᶻ (subst x (.v y) M))` (subst_rectify_outer)
    `=α subst z x (subst x Nˣᶻ (subst y Nʸᶻ M))` (substitution_lemma, subst_fvar_eq)
    `=α susbt z x (subst x Nˣᶻ M)` (subst_rectify_outer)
  -/
  theorem subst_rectify_inner {M N x y} : y ∉ fvar M ∨ y = x →
    subst x N M =α subst y N (subst x (.v y) M) := by
    intro hy
    cases Classical.em (y = x)
    case inl heqyx =>
      cases heqyx; rw [AlphaEquiv.subst_right (subst_congrα (.symm subst_refl) .refl)]
      exact AlphaEquiv.refl
    case inr hneyx =>
      have hy' := hy.resolve_right hneyx; clear hy
      have ⟨z, hz⟩ := List.exists_string_not_in (x :: y :: (fvar N ++ fvar M))
      simp only [List.mem_cons, List.mem_append, not_or] at hz
      have ⟨hnezx, hnezy, hzN, hzM⟩ := hz; clear hz
      have hxxzN : x ∉ (subst x (v z) N).fvar :=
        subst_fvar_notin_notin (by simp [mem_fvar_var_iff, Ne.symm hnezx])
      have hzxyM : z ∉ fvar (subst x (v y) M) :=
        subst_fvar_notin_notin_then_notin hzM (by simp [mem_fvar_var_iff, hnezy])
      rw [AlphaEquiv.subst_right (subst_rectify_outer (y:=x) (Or.inl ⟨hzxyM, hzN⟩))]
      rw [AlphaEquiv.subst_right (subst_congrα (substitution_lemma ⟨hxxzN, Ne.symm hneyx⟩) .refl)]
      rw [AlphaEquiv.subst_right (subst_congrα (subst_congrα (.symm (subst_nofree_same hy')) .refl) .refl)]
      rw [subst_var_eq]
      exact subst_rectify_outer (Or.inl ⟨hzM, hzN⟩)

  theorem redex_congrα {M M' N N' x y} : .lam x M =α .lam y M' → N =α N' → subst x N M =α subst y N' M' := by
    intro hMM' hNN'
    have ⟨hy, hequiv⟩ := AlphaEquiv.lam_iff_subst.mp hMM'
    rw [AlphaEquiv.subst_right (subst_congrα hequiv (.symm hNN'))]
    exact subst_rectify_inner hy

  /-
    Proof sketch:
    `   subst y L (subst x N M)`
    `=α subst y L (subst z N Mˣᶻ)` (subst_rectify_inner)
    `=α subst z (subst y L N) (subst y L Mˣᶻ)`
    `=α subst z (subst y L N) Mˣᶻ`
    `=α subst x (subst y L N) M` (subst_rectify_inner)
  -/
  theorem substitution_lemma_friend {M N L x y} : y ∉ fvar M ∨ y = x →
    subst y L (subst x N M) =α subst x (subst y L N) M := by
    intro h
    have ⟨z, hz⟩ := List.exists_string_not_in (y :: (fvar M ++ fvar L))
    simp only [List.mem_cons, List.mem_append, not_or] at hz
    have ⟨hnezy, hzM, hzL⟩ := hz; clear hz
    have hyxzM : y ∉ fvar (subst x (.v z) M) := by
      cases h
      case inl h => exact subst_fvar_notin_notin_then_notin h (by simp [mem_fvar_var_iff, Ne.symm hnezy])
      case inr h => cases h; exact subst_fvar_notin_notin (by simp [mem_fvar_var_iff, Ne.symm hnezy])
    rw [AlphaEquiv.subst_left (subst_congrα (subst_rectify_inner (y:=z) (Or.inl hzM)) .refl)]
    rw [AlphaEquiv.subst_left (substitution_lemma ⟨hzL, hnezy⟩)]
    rw [AlphaEquiv.subst_left (subst_congrα (.symm (subst_nofree_same hyxzM)) .refl)]
    exact AlphaEquiv.symm (subst_rectify_inner (Or.inl hzM))

end Substitution

end Λ

/- Listing main results -/
section MainResults

  open Λ

  theorem lam_equiv_iff_subst {M N x y} :
    .lam x M =α .lam y N ↔ ((y ∉ fvar M ∨ y = x) ∧ N =α subst x (.v y) M) :=
    Λ.AlphaEquiv.lam_iff_subst

  theorem subst_lamChange_comm {P₁ P₂ Q₁ Q₂ x y z} :
    .lam x (.v z) =α .lam y (.v w) → .lam x P₁ =α .lam y P₂ ∧ .lam x Q₁ =α .lam y Q₂ →
    .lam x (subst z P₁ Q₁) =α .lam y (subst w P₂ Q₂) :=
    Λ.subst_lamChange_comm

  theorem subst_rectify_inner {M N x y} : y ∉ fvar M ∨ y = x →
    subst x N M =α subst y N (subst x (.v y) M) :=
    Λ.subst_rectify_inner

  theorem subst_rectify_outer {M N x y z} : (z ∉ fvar M ∧ z ∉ fvar N) ∨ z = y →
    subst x N M =α subst z (.v y) (subst x (subst y (.v z) N) M) :=
    Λ.subst_rectify_outer

  theorem redex_congrα {M M' N N' x y} : .lam x M =α .lam y M' → N =α N' → subst x N M =α subst y N' M' :=
    Λ.redex_congrα

  theorem substitution_lemma {M N L x y} : x ∉ fvar L ∧ x ≠ y →
    subst y L (subst x N M) =α subst x (subst y L N) (subst y L M) :=
    Λ.substitution_lemma

  theorem substitution_lemma_friend {M N L x y} : y ∉ fvar M ∨ y = x →
    subst y L (subst x N M) =α subst x (subst y L N) M :=
    Λ.substitution_lemma_friend

end MainResults
