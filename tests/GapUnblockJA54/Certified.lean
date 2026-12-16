import GapUnblockJA54.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA54.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA54 "article.tex" using GapUnblockJA54.Proofs
