import GapUnblockJB1117.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1117.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1117 "article.tex" using GapUnblockJB1117.Proofs
