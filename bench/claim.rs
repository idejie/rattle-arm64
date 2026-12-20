mod files;
use std::io::{Read,Write};
fn main() {
    let mut input = Vec::new();
    std::io::stdin().read_to_end(&mut input).unwrap();
    let scene = files::Bytes {rest:&input}.scene();
    std::io::stdout().write_all(&files::ppm(&scene,&fast::render(&scene))).unwrap();
}
