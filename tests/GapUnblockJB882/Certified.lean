import GapUnblockJB882.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB882.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB882 "article.tex" using GapUnblockJB882.Proofs
