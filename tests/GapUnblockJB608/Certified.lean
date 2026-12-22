import GapUnblockJB608.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB608.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB608 "article.tex" using GapUnblockJB608.Proofs
