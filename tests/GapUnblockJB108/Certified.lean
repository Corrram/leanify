import GapUnblockJB108.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB108.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB108 "article.tex" using GapUnblockJB108.Proofs
