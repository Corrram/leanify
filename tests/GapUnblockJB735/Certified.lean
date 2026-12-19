import GapUnblockJB735.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB735.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB735 "article.tex" using GapUnblockJB735.Proofs
