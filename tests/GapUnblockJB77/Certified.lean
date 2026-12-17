import GapUnblockJB77.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB77.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB77 "article.tex" using GapUnblockJB77.Proofs
