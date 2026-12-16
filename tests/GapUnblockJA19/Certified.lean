import GapUnblockJA19.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA19.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA19 "article.tex" using GapUnblockJA19.Proofs
