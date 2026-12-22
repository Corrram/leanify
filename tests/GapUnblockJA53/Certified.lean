import GapUnblockJA53.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA53.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA53 "article.tex" using GapUnblockJA53.Proofs
