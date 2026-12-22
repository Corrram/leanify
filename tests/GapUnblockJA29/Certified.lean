import GapUnblockJA29.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA29.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA29 "article.tex" using GapUnblockJA29.Proofs
