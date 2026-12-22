import GapUnblockJB609.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB609.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB609 "article.tex" using GapUnblockJB609.Proofs
