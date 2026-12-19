import GapUnblockJB545.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB545.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB545 "article.tex" using GapUnblockJB545.Proofs
