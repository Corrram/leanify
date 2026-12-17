import GapUnblockJA74.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA74.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA74 "article.tex" using GapUnblockJA74.Proofs
