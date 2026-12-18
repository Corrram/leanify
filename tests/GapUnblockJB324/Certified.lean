import GapUnblockJB324.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB324.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB324 "article.tex" using GapUnblockJB324.Proofs
