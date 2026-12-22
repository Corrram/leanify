import GapUnblockJB626.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB626.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB626 "article.tex" using GapUnblockJB626.Proofs
