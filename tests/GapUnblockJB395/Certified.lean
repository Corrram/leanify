import GapUnblockJB395.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB395.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB395 "article.tex" using GapUnblockJB395.Proofs
