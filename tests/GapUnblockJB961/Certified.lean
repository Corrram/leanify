import GapUnblockJB961.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB961.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB961 "article.tex" using GapUnblockJB961.Proofs
