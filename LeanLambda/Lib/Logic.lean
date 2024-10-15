namespace Logic

open Classical

theorem em' : ¬ a ∨ a := by cases em a <;> simp_all
theorem not_iff_not_iff_iff : (¬ a ↔ ¬ b) ↔ (a ↔ b) := by cases em a <;> cases em b <;> simp [*]

theorem and_iff_and_iff_not_imp_left : ((a ∧ b) ↔ (a ∧ c)) ↔ (a → (b ↔ c)) := by cases em a <;> cases em b <;> cases em c <;> simp_all
theorem and_iff_and_iff_not_imp_right : ((a ∧ c) ↔ (b ∧ c)) ↔ (c → (a ↔ b)) := by cases em a <;> cases em b <;> cases em c <;> simp_all
theorem or_iff_or_iff_not_imp_left : ((a ∨ b) ↔ (a ∨ c)) ↔ (¬ a → (b ↔ c)) := by cases em a <;> cases em b <;> cases em c <;> simp_all
theorem or_iff_or_iff_not_imp_right : ((a ∨ c) ↔ (b ∨ c)) ↔ (¬ c → (a ↔ b)) := by cases em a <;> cases em b <;> cases em c <;> simp_all
theorem and_imp_and_iff_imp_left : (a ∧ b → a ∧ c) ↔ (a ∧ b → c) := by cases em a <;> cases em b <;> cases em c <;> simp_all
theorem and_imp_and_iff_imp_right : (b ∧ a → c ∧ a) ↔ (a ∧ b → c) := by cases em a <;> cases em b <;> cases em c <;> simp_all
theorem or_imp_or_iff_imp_left : (a ∨ b → a ∨ c) ↔ (¬ a ∧ b → c) := by cases em a <;> cases em b <;> cases em c <;> simp_all
theorem or_imp_or_iff_imp_right : (b ∨ a → c ∨ a) ↔ (¬ a ∧ b → c) := by cases em a <;> cases em b <;> cases em c <;> simp_all

theorem or_resolve_1_3_right : (a ∨ b) ∧ ¬ a ↔ b ∧ ¬ a := by cases em a <;> cases em b <;> simp_all
theorem or_resolve_1_3_left : ¬ a ∧ (b ∨ a) ↔ ¬ a ∧ b := by cases em a <;> cases em b <;> simp_all
theorem or_resolve_1_2 : ¬ a ∧ (a ∨ b) ↔ ¬ a ∧ b := by cases em a <;> cases em b <;> simp_all
theorem or_resolve_2_3 : (b ∨ a) ∧ ¬ a ↔ b ∧ ¬ a := by cases em a <;> cases em b <;> simp_all
theorem or_resolve_1_3_right' : (¬ a ∨ b) ∧ a ↔ b ∧ a := by cases em a <;> cases em b <;> simp_all
theorem or_resolve_1_3_left' : a ∧ (b ∨ ¬ a) ↔ a ∧ b := by cases em a <;> cases em b <;> simp_all
theorem or_resolve_1_2' : a ∧ (¬ a ∨ b) ↔ a ∧ b := by cases em a <;> cases em b <;> simp_all
theorem or_resolve_2_3' : (b ∨ ¬ a) ∧ a ↔ b ∧ a := by cases em a <;> cases em b <;> simp_all

theorem and_resolve_1_3_right : (a ∧ b) ∨ ¬ a ↔ b ∨ ¬ a := by cases em a <;> cases em b <;> simp_all
theorem and_resolve_1_3_left : ¬ a ∨ (b ∧ a) ↔ ¬ a ∨ b := by cases em a <;> cases em b <;> simp_all
theorem and_resolve_1_2 : ¬ a ∨ (a ∧ b) ↔ ¬ a ∨ b := by cases em a <;> cases em b <;> simp_all
theorem and_resolve_2_3 : (b ∧ a) ∨ ¬ a ↔ b ∨ ¬ a := by cases em a <;> cases em b <;> simp_all
theorem and_resolve_1_3_right' : (¬ a ∧ b) ∨ a ↔ b ∨ a := by cases em a <;> cases em b <;> simp_all
theorem and_resolve_1_3_left' : a ∨ (b ∧ ¬ a) ↔ a ∨ b := by cases em a <;> cases em b <;> simp_all
theorem and_resolve_1_2' : a ∨ (¬ a ∧ b) ↔ a ∨ b := by cases em a <;> cases em b <;> simp_all
theorem and_resolve_2_3' : (b ∧ ¬ a) ∨ a ↔ b ∨ a := by cases em a <;> cases em b <;> simp_all

theorem and_1_3_right : (a ∧ b) ∧ c ↔ (c ∧ b) ∧ a := by cases em a <;> cases em b <;> cases em c <;> simp_all
theorem and_2_3_right : (a ∧ b) ∧ c ↔ (a ∧ c) ∧ b := by cases em a <;> cases em b <;> cases em c <;> simp_all
theorem and_rl3_right : a ∧ (b ∧ c) ↔ b ∧ (c ∧ a) := by cases em a <;> cases em b <;> cases em c <;> simp_all
theorem and_rr3_right : a ∧ (b ∧ c) ↔ c ∧ (a ∧ b) := by cases em a <;> cases em b <;> cases em c <;> simp_all
theorem and_rl3_left : (a ∧ b) ∧ c ↔ (b ∧ c) ∧ a := by cases em a <;> cases em b <;> cases em c <;> simp_all
theorem and_rr3_left : (a ∧ b) ∧ c ↔ (c ∧ a) ∧ b := by cases em a <;> cases em b <;> cases em c <;> simp_all
theorem and_1_2_left : a ∧ (b ∧ c) ↔ b ∧ (a ∧ c) := by cases em a <;> cases em b <;> cases em c <;> simp_all
theorem and_1_3_left : a ∧ (b ∧ c) ↔ c ∧ (b ∧ a) := by cases em a <;> cases em b <;> cases em c <;> simp_all
theorem or_1_3_right : (a ∨ b) ∨ c ↔ (c ∨ b) ∨ a := by cases em a <;> cases em b <;> cases em c <;> simp_all
theorem or_2_3_right : (a ∨ b) ∨ c ↔ (a ∨ c) ∨ b := by cases em a <;> cases em b <;> cases em c <;> simp_all
theorem or_rl3_right : a ∨ (b ∨ c) ↔ b ∨ (c ∨ a) := by cases em a <;> cases em b <;> cases em c <;> simp_all
theorem or_rr3_right : a ∨ (b ∨ c) ↔ c ∨ (a ∨ b) := by cases em a <;> cases em b <;> cases em c <;> simp_all
theorem or_rl3_left : (a ∨ b) ∨ c ↔ (b ∨ c) ∨ a := by cases em a <;> cases em b <;> cases em c <;> simp_all
theorem or_rr3_left : (a ∨ b) ∨ c ↔ (c ∨ a) ∨ b := by cases em a <;> cases em b <;> cases em c <;> simp_all
theorem or_1_2_left : a ∨ (b ∨ c) ↔ b ∨ (a ∨ c) := by cases em a <;> cases em b <;> cases em c <;> simp_all
theorem or_1_3_left : a ∨ (b ∨ c) ↔ c ∨ (b ∨ a) := by cases em a <;> cases em b <;> cases em c <;> simp_all

theorem ite_map {α β} {c : Prop} [inst : Decidable c] {x y : α} {f : α → β} : f (if c then x else y) = if c then f x else f y := by cases inst <;> simp [*]

theorem iff_relax {a b c : Prop} : (a ∨ b → c) → (c → (a ↔ b)) → (a ↔ b) := by cases em a <;> cases em b <;> cases em c <;> simp_all
theorem iff_relax' {a b c : Prop} : (a → c) → (b → c) → (c → (a ↔ b)) → (a ↔ b) := by cases em a <;> cases em b <;> cases em c <;> simp_all
theorem imp_relax_left {a b : Prop} : (a → b) → (a ↔ a ∧ b) := by cases em a <;> cases em b <;> simp_all
theorem imp_relax_right {a b : Prop} : (a → b) → (a ↔ b ∧ a) := by cases em a <;> cases em b <;> simp_all
