import GapUnblockJA6.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA6.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA6 "article.tex" using GapUnblockJA6.Proofs
