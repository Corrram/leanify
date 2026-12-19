import GapUnblockJB1721.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1721.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1721 "article.tex" using GapUnblockJB1721.Proofs
