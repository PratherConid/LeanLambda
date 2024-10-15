inductive Tree where
  | leaf : Tree
  | node : List Tree → Tree
deriving Repr, BEq
