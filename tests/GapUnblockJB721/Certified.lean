import GapUnblockJB721.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB721.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB721 "article.tex" using GapUnblockJB721.Proofs
