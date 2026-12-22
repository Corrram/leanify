import GapUnblockJB927.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB927.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB927 "article.tex" using GapUnblockJB927.Proofs
