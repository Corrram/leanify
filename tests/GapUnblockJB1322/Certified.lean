import GapUnblockJB1322.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1322.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1322 "article.tex" using GapUnblockJB1322.Proofs
