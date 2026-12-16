import GapUnblockJA24.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA24.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA24 "article.tex" using GapUnblockJA24.Proofs
