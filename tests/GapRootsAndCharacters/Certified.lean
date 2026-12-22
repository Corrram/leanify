import GapRootsAndCharacters.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRootsAndCharacters.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRootsAndCharacters "article.tex" using GapRootsAndCharacters.Proofs
