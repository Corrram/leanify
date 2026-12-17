import GapUnblockJB194.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB194.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB194 "article.tex" using GapUnblockJB194.Proofs
