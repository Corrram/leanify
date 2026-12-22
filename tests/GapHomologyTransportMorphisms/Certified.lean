import GapHomologyTransportMorphisms.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapHomologyTransportMorphisms.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapHomologyTransportMorphisms "article.tex" using GapHomologyTransportMorphisms.Proofs
