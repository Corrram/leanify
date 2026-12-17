import GapUnblockJA76.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA76.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA76 "article.tex" using GapUnblockJA76.Proofs
